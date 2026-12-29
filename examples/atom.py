#!/usr/bin/env python3
"""Exact initial-run probabilities for eight traversals on ONE uniform di-sk tree.

Python 3.10+, standard library. This evaluates the limiting law. An asterisk
means that the coordinate is marginalized. No tree, size, or sample search.
"""
import argparse
import json
from decimal import Decimal, InvalidOperation
from dataclasses import dataclass
from fractions import Fraction as F
from math import isqrt

NAMES = ("top", "rtop", "iop", "riop", "pop", "rpop", "lop", "rlop")
ORDERS = ("NLR", "NRL", "LNR", "RNL", "LRN", "RLN")
SIGNS = ("+", "-")
FREE = (None,) * 8


@dataclass(frozen=True, slots=True)
class Q2:
    """a + b sqrt(2), with exact normalization and ordering."""
    a: F = F(0)
    b: F = F(0)

    def __post_init__(self):
        if type(self.a) is not F:
            object.__setattr__(self, "a", F(self.a))
        if type(self.b) is not F:
            object.__setattr__(self, "b", F(self.b))

    def __add__(self, other):
        if not isinstance(other, Q2):
            other = Q2(other)
        return Q2(self.a + other.a, self.b + other.b)

    __radd__ = __add__

    def __neg__(self):
        return Q2(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        if not isinstance(other, Q2):
            return Q2(self.a * other, self.b * other)
        a, b, c, d = self.a, self.b, other.a, other.b
        return Q2(a*c + 2*b*d, a*d + b*c)

    __rmul__ = __mul__

    def __truediv__(self, other):
        if not isinstance(other, Q2):
            return Q2(self.a / other, self.b / other)
        c, d = other.a, other.b
        norm = c*c - 2*d*d
        if norm == 0:
            raise ZeroDivisionError("zero in Q(sqrt(2))")
        return self * Q2(c / norm, -d / norm)

    def __pow__(self, k):
        if type(k) is not int or k < 0:
            raise ValueError("nonnegative integer exponent required")
        p, t = Q2(1), self
        while k:
            if k % 2:
                p = p * t
            k //= 2
            if k:
                t = t * t
        return p

    def sign(self):
        a, b = self.a, self.b
        if a == b == 0:
            return 0
        if a*b >= 0:
            return 1 if a + b > 0 else -1
        dominant = a if a*a > 2*b*b else b
        return 1 if dominant > 0 else -1

    def interval(self, epsilon):
        """Return lower, upper, m, k proving k/m <= sqrt(2) < (k+1)/m."""
        if epsilon <= 0:
            raise ValueError("positive tolerance required")
        if self.b == 0:
            return self.a, self.a, 1, 1
        m = abs(self.b) // epsilon + 1
        k = isqrt(2*m*m)
        u, v = sorted((self.a + self.b*F(k, m), self.a + self.b*F(k+1, m)))
        return max(F(0), u), min(F(1), v), m, k


ZERO, ONE = Q2(), Q2(1)
RHO, TAU = Q2(3, -2), Q2(0, F(1, 2))
ALL_PLUS = RHO / (ONE - RHO)


@dataclass(frozen=True, slots=True)
class Pair:
    """Finite weight and one marked continuation, with u^2 = 0."""
    w: Q2 = ZERO
    v: Q2 = ZERO

    def __add__(self, other):
        return Pair(self.w + other.w, self.v + other.v)

    def __sub__(self, other):
        return Pair(self.w - other.w, self.v - other.v)

    def __mul__(self, other):
        return Pair(self.w * other.w, self.w * other.v + self.v * other.w)

    def __truediv__(self, other):
        c = self.w / other.w
        return Pair(c, (self.v - c * other.v) / other.w)


D0, D1, ROOT = Pair(), Pair(ONE), Pair(RHO)
BASE = {"+": Pair(TAU - ALL_PLUS, ONE), "-": Pair(TAU, ONE)}


def rank(q):
    return sum(1 + x for x in q if x is not None)


def root_sign(child):
    # A nonnegative int denotes the empty tree or a positive chain.
    if child == 0:
        return None
    return "+" if type(child) is int else child


def transfer(q, s, left, right):
    """Restrict both children simultaneously, or return None on contradiction."""
    targets = {"L": [None]*8, "R": [None]*8}
    kids = {"L": left, "R": right}
    for i, x in enumerate(q):
        if x is None:
            continue
        offset = 0
        passed = None
        if i < 6:
            for part in ORDERS[i]:
                if part == "N":
                    if s == "-":
                        break
                    offset += 1
                elif type(kids[part]) is int:
                    offset += kids[part]
                else:
                    passed = part
                    break
        elif s == "+":
            offset = 1
            if right != 0:
                if i == 6 and root_sign(left) == "+":
                    offset += 1
            elif type(left) is int:
                offset += left
            else:
                passed = "L"
        if x < offset or (passed is None and x != offset):
            return None
        if passed is not None:
            targets[passed][i] = x - offset
    return tuple(targets["L"]), tuple(targets["R"])


def two_chains(q):
    """Total finite mass with a negative root and two positive (possibly empty) chains.

    For lengths i,j the word statistics are 0,0,i,j,i+j,i+j,0,0.
    Sum these classes in closed form before routing any recursive queries.
    """
    if any(q[i] not in (None, 0) for i in (0, 1, 6, 7)):
        return ZERO
    left, right = q[2:4]
    totals = {v for v in q[4:6] if v is not None}
    if not totals:
        def geometric(x):
            return ONE / (ONE - RHO) if x is None else RHO**x
        return RHO * geometric(left) * geometric(right)
    if len(totals) != 1:
        return ZERO
    t = totals.pop()
    if left is None and right is None:
        count = t + 1
    elif left is None or right is None:
        count = int((right if left is None else left) <= t)
    else:
        count = int(left + right == t)
    return (RHO ** (t+1)) * count


def branches(q):
    """Only the finitely many child summary classes of Section 8.1."""
    h = 1 + max(x for x in q if x is not None)
    lefts = (*range(h+1), "+", "-")
    for s in SIGNS:
        if any(q[i] is not None and (q[i] == 0) != (s == "-")
               for i in (0, 1, 6, 7)):
            continue
        rights = (0, "-") if s == "+" else (*range(h+1), "+")
        for left in lefts:
            # If left is a chain, a second chain has either been summed in
            # two_chains (negative root), or makes an all-positive parent.
            routes = (rights[-1],) if type(left) is int else rights
            for right in routes:
                constraints = transfer(q, s, left, right)
                if constraints is not None:
                    p, r = constraints
                    yield s, left, p, right, r


def solve_row_pair(q, known):
    """Both root signs at a single query, after all strict subqueries."""
    h = 1 + max(x for x in q if x is not None)
    weights = [D1]
    for _ in range(1, h):
        weights.append(weights[-1] * ROOT)
    weights.append(Pair(RHO**h / (ONE - RHO)))

    def weight(kind, sub):
        if type(kind) is int:
            if sub != FREE:
                raise ArithmeticError("constraint on a constant class")
            return weights[kind]
        return known[sub][kind]

    k = {s: {t: D0 for t in SIGNS} for s in SIGNS}
    rhs = {"+": D0, "-": Pair(two_chains(q))}
    for s, left, p, right, r in branches(q):
        if p == q:
            if r != FREE:
                raise ArithmeticError("duplicated coordinate")
            k[s][left] += ROOT * weight(right, r)
        elif r == q:
            if p != FREE:
                raise ArithmeticError("duplicated coordinate")
            k[s][right] += ROOT * weight(left, p)
        else:
            rhs[s] += ROOT * weight(left, p) * weight(right, r)

    for s in SIGNS:
        row = k[s]["+"].w + k[s]["-"].w
        if row.sign() < 0 or (ONE - RHO - row).sign() < 0:
            raise ArithmeticError("failed contraction bound")

    a, b = D1 - k["+"]["+"], D0 - k["+"]["-"]
    c, d = D0 - k["-"]["+"], D1 - k["-"]["-"]
    det = a*d - b*c
    if det.w.sign() <= 0:
        raise ArithmeticError("nonpositive determinant")
    x, y = rhs["+"], rhs["-"]
    plus, minus = (d*x - b*y) / det, (a*y - c*x) / det
    if a*plus+b*minus != x or c*plus+d*minus != y:
        raise ArithmeticError("nonzero equation residual")
    out = {"+": plus, "-": minus}
    for s, t in out.items():
        if min(t.w.sign(), (BASE[s].w-t.w).sign(),
               t.v.sign(), (ONE-t.v).sign()) < 0:
            raise ArithmeticError("invalid mass")
    return out


def evaluate(query):
    """Return both conditional pairs and the number of reachable queries."""
    q = tuple(query)
    if len(q) != 8 or any(x is not None and (type(x) is not int or x < 0)
                          for x in q):
        raise ValueError("eight nonnegative integers or None required")
    seen, pending = {FREE, q}, ([] if q == FREE else [q])
    # Use a work list instead of Python recursion, even for long initial runs.
    while pending:
        current = pending.pop()
        for _, _, p, _, r in branches(current):
            for sub in (p, r):
                if sub != current and rank(sub) >= rank(current):
                    raise ArithmeticError("nondecreasing subquery")
                if sub not in seen:
                    seen.add(sub)
                    pending.append(sub)
    table = {FREE: BASE}
    for sub in sorted(seen - {FREE}, key=rank):
        table[sub] = solve_row_pair(sub, table)
    return table[q], len(table)


def probability(query):
    result, _ = evaluate(query)
    return (result["+"].v + result["-"].v) / 2



def digits(n):
    return format(Decimal(n), 'f')


def rational(x):
    a = digits(x.numerator)
    return a if x.denominator == 1 else a + '/' + digits(x.denominator)


def natural(text):
    if not text.isascii() or not text.isdecimal():
        raise ValueError("expected a nonnegative integer")
    return int(Decimal(text))


def tolerance(text):
    try:
        return F(text)
    except ValueError:
        if '/' in text:
            a, b = text.strip().split('/')
            return F(natural(a.strip()), natural(b.strip()))
        try:
            x = Decimal(text)
        except InvalidOperation as err:
            raise ValueError("invalid rational") from err
        if not x.is_finite():
            raise ValueError("finite rational required")
        return F(x)


def render(value, depth=0):
    """Emit exact JSON numbers, even for very large integer bounds."""
    if type(value) is int:
        return digits(value)
    if not isinstance(value, (dict, tuple, list)):
        return json.dumps(value, ensure_ascii=False)
    if isinstance(value, dict):
        start, end = '{', '}'
        parts = [json.dumps(key) + ': ' + render(item, depth+1)
                 for key, item in value.items()]
    else:
        start, end = '[', ']'
        parts = [render(item, depth+1) for item in value]
    if not parts:
        return start + end
    nl = chr(10) + '  ' * depth
    return start + nl + '  ' + (',' + nl + '  ').join(parts) + nl + end


def certificate(query, epsilon):
    epsilon = F(epsilon)
    if epsilon <= 0:
        raise ValueError("positive tolerance required")
    result, count = evaluate(query)
    exact = (result["+"].v + result["-"].v) / 2
    lo, hi, m, k = exact.interval(epsilon)
    if not (0 <= lo <= hi <= 1 and hi-lo < epsilon and
            k*k <= 2*m*m < (k+1)*(k+1)):
        raise ArithmeticError("invalid rational enclosure")
    # The two breadth-first coordinates and rtop are bounded by top.
    tail = max(1, ((5*epsilon.denominator - 1)//epsilon.numerator).bit_length())
    n = -((-1152 * epsilon.denominator**2) // epsilon.numerator**2)
    return {
        "order": NAMES, "query": query, "epsilon": rational(epsilon),
        "exact_a_plus_b_sqrt2": [rational(exact.a), rational(exact.b)],
        "interval": [rational(lo), rational(hi)],
        "sqrt2_bracket_m_k": [m, k],
        "tail_h_for_epsilon": tail, "tv_n_for_epsilon": n,
        "reachable_queries_including_free": count,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("coordinates", nargs=8, help="integer or quoted '*'")
    parser.add_argument("--epsilon", default="1/1000000", help="positive rational")
    args = parser.parse_args()
    try:
        q = tuple(None if i == "*" else natural(i) for i in args.coordinates)
        result = certificate(q, tolerance(args.epsilon))
    except (ValueError, ZeroDivisionError) as err:
        parser.error(str(err))
    print(render(result))


if __name__ == "__main__":
    main()
