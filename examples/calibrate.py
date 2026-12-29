"""Targeted tests only. Literal words vs finite summaries, no tree search."""
from collections import deque
from itertools import takewhile
ORDERS = ('NLR','NRL','LNR','RNL','LRN','RLN')
def node(s,l=None,r=None): return s,l,r
def legal(t,check=True):
    if t is None: return True
    s,l,r=t
    return s in ('+', '-') and (not check or not r or r[0]!=s) and legal(l,check) and legal(r,check)
def direct(t):
    def dfs(a,order):
        if not a: return ''
        s,l,r=a
        words={'N':s,'L':dfs(l,order),'R':dfs(r,order)}
        return ''.join(words[x] for x in order)
    def bfs(reverse):
        q=deque([t]); out=''
        while q:
            a=q.popleft()
            if not a: continue
            s,l,r=a;out+=s
            q.extend((r,l) if reverse else (l,r))
        return out
    return tuple(dfs(t,o) for o in ORDERS)+(bfs(False),bfs(True))
def run(w): return len(tuple(takewhile(lambda x:x=='+',w)))
def clip(w,h):
    j=run(w)
    if j>=h: return '+'*h
    return w[:j+1]
def summary(t,h):
    if not t: return ('',('',)*6,(('',)*h,)*2)
    s,l,r=t
    ls,L,U=summary(l,h);rs,R,V=summary(r,h)
    if rs==s: raise ValueError('right edge')
    # Independent spelling of the six concatenations, including both postorders.
    d=(s+L[0]+R[0],s+R[1]+L[1],L[2]+s+R[2],R[3]+s+L[3],L[4]+R[4]+s,R[5]+L[5]+s)
    A=(s,)+tuple(clip(x+y,h) for x,y in zip(U[0][:-1],V[0][:-1]))
    B=(s,)+tuple(clip(y+x,h) for x,y in zip(U[1][:-1],V[1][:-1]))
    return s,tuple(clip(x,h) for x in d),(A,B)
def words(t,h):
    _,d,levels=summary(t,h)
    return d+tuple(clip(''.join(rows),h) for rows in levels)
p=node('+');m=node('-');L=node('+',m);R=node('+',None,m);bad=node('+',None,p)
a=node('+',node('+',p));b=node('+',node('+',m))
fork=node('+',p,m)
# A forced all-positive subtree is exhausted, so postorder next sees the right minus.
chain=node('+',None,node('-',None,p))
cases=[('empty',None,(0,)*8),('positive',p,(1,)*8),('negative',m,(0,)*8),
 ('left',L,(1,1,0,1,0,0,1,1)),('right',R,(1,1,1,0,0,0,1,1)),
 ('deep+',a,(3,)*8),('deep-',b,(2,2,0,2,0,0,2,2)),
 ('fork',fork,(2,1,2,0,1,0,2,1)),('right-chain',chain,(1,1,1,1,1,1,1,1))]
for name,t,expect in cases:
    assert legal(t)
    full=direct(t);got=tuple(map(run,full)); assert got==expect,(name,got,expect)
    v=words(t,2); assert v==tuple(clip(x,2) for x in full)
    assert tuple(clip(x,1) for x in v)==words(t,1)
    print(name,full,got,'cap2',v)
assert not legal(bad) and legal(bad,False) and tuple(map(run,direct(bad)))==(2,)*8
try: summary(bad,2)
except ValueError: pass
else: raise AssertionError('bad edge not caught')
assert summary(a,2)[2]==summary(b,2)[2] and words(a,2)[4]!=words(b,2)[4]
assert all(w=='-+' or w=='+-' for w in direct(R))
assert direct(chain)[6]=='+-+' and direct(chain)[6][::2]=='++'
print('PASS mutation accepts illegal ++ right edge; depth-only view collides; chain visits 0,2 omit forced minus at 1.')

assert not legal(node('')) and not legal(node('+-'))
