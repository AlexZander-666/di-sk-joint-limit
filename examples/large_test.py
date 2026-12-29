"""Verify the reviewer witness, its boundary control and a long literal ratio."""
import json, subprocess, sys
from decimal import Decimal
from fractions import Fraction as F


def read_ratio(x):
    return F(*(int(Decimal(i)) for i in x.split('/')))


for d, arg in [(2148,'1e-2148'),(2149,'1e-2149'),(4300,'1/'+'1'+'0'*4300)]:
    raw = subprocess.check_output([sys.executable, '-IB','atom.py',
        *'11000011', '--epsilon', arg])
    obj = json.loads(raw, parse_int=lambda x: int(Decimal(x)))
    e = F(1,10**d)
    assert read_ratio(obj['epsilon']) == e
    assert obj['tv_n_for_epsilon'] == 1152*10**(2*d)
    h = obj['tail_h_for_epsilon']
    assert F(5, 2**h) <= e < F(5, 2**(h-1))
    m,k = obj['sqrt2_bracket_m_k']
    assert m == F(91,32)//e+1 and k*k <= 2*m*m < (k+1)**2
    lo,hi = map(read_ratio,obj['interval'])
    assert lo == -4+F(91*k,32*m) and hi == -4+F(91*(k+1),32*m)
    assert 0 <= lo <= hi <= 1 and hi-lo < e
    print(d, 'PASS', len(raw), 'bytes')
