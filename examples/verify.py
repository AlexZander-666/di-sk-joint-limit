#!/usr/bin/env python3
"""Deterministic controls. Run in a fresh process with python3 -IB verify.py."""
from contextlib import redirect_stdout
from fractions import Fraction as F
from hashlib import sha256
from io import StringIO
from pathlib import Path
import json
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
MODULE = runpy.run_path(str(HERE / "atom.py"))
probability = MODULE["probability"]
evaluate = MODULE["evaluate"]
certificate = MODULE["certificate"]
RHO, TAU = MODULE["RHO"], MODULE["TAU"]
ZERO, ONE = MODULE["ZERO"], MODULE["ONE"]
FREE, NAMES = MODULE["FREE"], MODULE["NAMES"]


def require(condition, label):
    if not condition:
        raise AssertionError(label)


def query(**kwargs):
    require(set(kwargs) <= set(NAMES), "unknown coordinate")
    return tuple(kwargs.get(k) for k in NAMES)


def exact(label, q, a, b):
    got = probability(q)
    require((got.a, got.b) == (F(a), F(b)), (label, got, a, b))
    print(f"{label} = ({got.a}, {got.b})")


def bracket(cert):
    """Check the rational endpoints using integers, independent of Q2.sign."""
    a, b = map(F, cert["exact_a_plus_b_sqrt2"])
    lo, hi = map(F, cert["interval"])
    eps = F(cert["epsilon"])
    m, k = cert["sqrt2_bracket_m_k"]
    require(m > 0 and k >= 0 and k*k <= 2*m*m < (k+1)**2, "root certificate")
    x, y = sorted((a+b*F(k, m), a+b*F(k+1, m)))
    require((lo, hi) == (max(x, F(0)), min(y, F(1))), "endpoints")
    require(0 <= lo <= hi <= 1 and hi-lo < eps, "width")
    h, n = cert["tail_h_for_epsilon"], cert["tv_n_for_epsilon"]
    require(h >= 1 and F(5, 2**h) <= eps, "tail")
    require(n >= 1 and n*eps*eps >= 1152, "tv modulus")


def fails(call):
    try:
        call()
    except ValueError:
        return True
    return False


def main():
    stream = StringIO()
    with redirect_stdout(stream):
        runpy.run_path(str(HERE / "calibrate.py"), run_name="__main__")
    log = stream.getvalue().encode()
    require(log == (HERE / "calibration.log").read_bytes(), "calibration replay")
    print("literal word and clipped-summary replay", sha256(log).hexdigest())

    require(RHO * (3 + 4*TAU) == ONE, "context mass")
    require(RHO * (1 + TAU) * (1 + 2*TAU) == TAU, "tree mass")
    require(2 * (TAU - MODULE["ALL_PLUS"]) == ONE, "success bound")
    require(ONE - RHO*RHO == 6*RHO - 2*RHO*RHO, "radical roots")
    require((RHO * (3 + 3*TAU) - 1).sign() < 0, "missing continuation sign")
    require((RHO * (4 + 4*TAU) - 1).sign() > 0, "extra empty class")
    print("critical weight, two orientations, wrong-weight mutations PASS")

    exact("free total", FREE, 1, 0)
    exact("root negative", query(top=0), F(1, 2), 0)
    exact("Fu Theorem 11 support rtop != rlop", query(rtop=3, rlop=2), 0, 0)
    exact("level gap > 1 impossible", query(lop=3, rlop=1), 0, 0)
    exact("opposite root observations", query(top=0, lop=1), 0, 0)

    # One-coordinate regression values. Fu et al., Theorem 11 gives the equalities.
    for name in ("top", "iop", "riop", "pop", "rpop"):
        exact(name+"=2", query(**{name: 2}), F(9, 4), F(-3, 2))
    for name in ("rtop", "rlop"):
        exact(name+"=2", query(**{name: 2}), -7, 5)
    exact("lop=2", query(lop=2), 3, -2)

    # Liu, Theorem 2, after setting the sign marker to one where present.
    exact("Liu (1) riop,rpop 0,0", query(riop=0, rpop=0), 1, F(-1, 2))
    exact("Liu (2) iop,rpop 0,0", query(iop=0, rpop=0), F(-29, 14), F(23, 14))
    exact("Liu (3) riop,pop 0,0", query(riop=0, pop=0), F(1, 4), 0)
    exact("Liu (3) riop,pop 1,0", query(riop=1, pop=0), F(1, 2), F(-1, 4))
    exact("Liu (3) riop,pop 0,1", query(riop=0, pop=1), F(1, 2), F(-1, 4))
    require(probability(query(riop=0, pop=0)) != MODULE["Q2"](-1, F(3, 4)),
            "omitted S in Liu (3)")

    # Full-atom regression case used in example.json.
    x = (1, 1, 0, 0, 0, 0, 1, 1)
    exact("first-leaf eight-coordinate atom", x, -4, F(91, 32))
    z, _ = evaluate(x)
    require(z["-"] == MODULE["D0"], "root restriction")
    require(z["+"].w == RHO * F(3, 8) * (TAU/2), "finite side mass")
    require(z["+"].v == 2 * probability(x), "root mixture")

    # The fork prefix crosses a positive child in postorder. Its two
    # breadth-first values are forced by the two preorder values.
    fork = (2, 1, 2, 0, 1, 0, 2, 1)
    marginal = probability(fork[:6] + (None, None))
    require(marginal == probability(fork[:6]+(1, 1)) + probability(fork),
            "joint projection")
    require(probability(fork).sign() > 0, "positive fork mass")
    require(probability(fork[:6]+(1, 1)) == ZERO, "false projection")
    # The four-node witness separates lop from both top and rtop.
    with redirect_stdout(StringIO()):
        cal = runpy.run_path(str(HERE / "calibrate.py"))
    node, p, m = cal["node"], cal["p"], cal["m"]
    tree = node("+", node("+", p), m)
    sep = tuple(map(cal["run"], cal["direct"](tree)))
    require(sep == (3, 1, 3, 0, 2, 0, 2, 1), "breadth projection")
    require(probability(sep).sign() > 0 and
            probability(sep) == probability(sep[:6]+(None, None)) and
            probability(sep[:6]+(3, 1)) == ZERO, "incorrect breadth value")
    print("level projection, wrong projection and four-node witness PASS")

    mass = MODULE["two_chains"]
    require(mass(query(top=0)) == RHO/((ONE-RHO)**2), "free chain lengths")
    require(mass(query(iop=2)) == RHO**3/(ONE-RHO), "one fixed length")
    require(mass(query(pop=2)) == 3*RHO**3, "three splits of length two")
    require(mass(query(pop=2, riop=1)) == RHO**3, "fixed complementary length")
    require(mass(query(pop=2, rpop=3)) == ZERO, "incompatible sums")
    require(mass(query(iop=2, riop=1, pop=2)) == ZERO, "incompatible lengths")
    print("closed sum over two positive chains PASS")

    for q, eps in [(x, F(1, 10**7)), (fork, F(1, 10**32)),
                   (FREE, F(9)), (query(riop=0, pop=0), F(3, 137))]:
        cert = certificate(q, eps)
        bracket(cert)
    cli = subprocess.run([sys.executable, "-IB", str(HERE / "atom.py"),
                          *map(str, x), "--epsilon", "1/10000000"],
                         check=True, capture_output=True, text=True)
    rec = json.loads(cli.stdout)
    require(rec == json.loads(json.dumps(certificate(x, F(1, 10**7)))), "restart")
    bracket(rec)
    bad = dict(rec, sqrt2_bracket_m_k=[rec["sqrt2_bracket_m_k"][0],
                                      rec["sqrt2_bracket_m_k"][1]+1])
    try:
        bracket(bad)
    except AssertionError as err:
        require(str(err) == "root certificate", "bad rejection reason")
    else:
        raise AssertionError("bad bracket accepted")
    require(fails(lambda: certificate(x, 0)), "zero epsilon")
    require(fails(lambda: certificate(x, -1)), "negative epsilon")
    require(fails(lambda: probability((-1,) + FREE[1:])), "negative coordinate")
    require(fails(lambda: probability(x[:-1])), "short query")
    print("exact enclosures, changed integer, fresh CLI, invalid inputs PASS")
    print("ALL TARGETED CHECKS PASS")


if __name__ == "__main__":
    main()
