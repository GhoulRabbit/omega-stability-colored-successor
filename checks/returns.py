"""Exact small checks for the return graphs. Python 3, standard library."""
from collections import deque, Counter
from itertools import product
from math import prod

def paths(g,source,bit):
    # Include each nonempty walk with its prescribed first edge.
    ne = len(g)
    e = 2*source + bit
    root = (g[e],tuple(int(j == e) for j in range(ne)))
    reached = {root}
    todo = deque([root])
    while todo:
        u,col = todo.popleft()
        for edge in (2*u,2*u+1):
            new = list(col)
            new[edge] = min(2, new[edge]+1)
            state = (g[edge],tuple(new))
            if state not in reached:
                reached.add(state)
                todo.append(state)
    return {v: sorted(c for x,c in reached if x == v) for v in range(ne//2)}

def shapes(n):
    if n == 1:
        yield (0,0)
        return
    for g in product(range(n), repeat=2*n):
        if n == 2 and 1 in g[:2] and 0 in g[2:]:
            yield g

def graph(g):
    return {(i,k):paths(g,i,k) for i in range(len(g)//2) for k in range(2)}

def endos(g):
    n=len(g)//2
    grid=graph(g)
    for f in product(range(n),repeat=n):
        if any(f[f[v]] != f[v] for v in range(n)): continue
        opts=[grid[(f[i//2],i%2)][f[dst]] for i,dst in enumerate(g)]
        yield (f,opts)

def example():
    g=(0,1,0,0)
    grid=graph(g)
    identity=(0,1)
    crush=(0,0)
    L=[(identity,['a','b','c','d']),(identity,['a','b','c','dbdbd']),
       (crush,['a','bcaa','a','bcaabc']),(crush,['aa','bcbcaa','aa','bcbcaa'])]
    maps=[]
    for f,row in L:
        matrix=tuple(tuple(min(2,s.count(c)) for c in 'abcd') for s in row)
        for i,s in enumerate(row):
            v=f[i//2]
            assert (ord(s[0])-97)%2==i%2
            for c in s:
                e=ord(c)-97
                assert v==e//2
                v=g[e]
            assert v==f[g[i]] and matrix[i] in grid[(f[i//2],i%2)][v]
        assert stable(matrix)
        if maps: assert absorbed(maps[-1],(f,matrix))
        maps.append((f,matrix))
    assert list(map(quiet,maps))==[True,False,True,False]
    assert [surplus(maps[i]) for i in (0,2)]==[2,1]


def stable(A):
    # Columns of A^2 are A-weighted sums. Reject at the first discrepancy.
    n=len(A)
    for c in A:
        for i in range(n):
            z=sum(a[i]*k for k,a in zip(c,A))
            if c[i]!=min(z,2):return False
    return True

def mul(A,B):
    n=len(A)
    return tuple(tuple(min(2,sum(a[i]*k for k,a in zip(c,A))) for i in range(n)) for c in B)

def absorbed(E,F):
    f,P=E
    g,Q=F
    if any(f[g[i]]!=g[i] or g[f[i]]!=g[i] for i in range(len(f))):return False
    return mul(P,Q)==Q and mul(Q,P)==Q

def quiet(X):
    return all(x[i]<2 for i,x in enumerate(X[1]))

def surplus(X):
    f,P=X
    return sum(x[i]==1 for i,x in enumerate(P))-len(set(f))

def data(g):
    N=0
    eq=[]
    for f,opts in endos(g):
        N+=prod(map(len,opts))
        eq.extend((f,P) for P in product(*opts) if stable(P))
    lo=[x for x in eq if quiet(x)]
    hi=[x for x in eq if not quiet(x)]
    return N,lo,hi

def check(g):
    N,lo,hi=data(g)
    out=Counter(shapes=1,candidates=N,thin=len(lo),thick=len(hi))
    for x in lo:
        assert len(set(x[0]))<=surplus(x)<=len(g)//2
        for y in lo:
            if absorbed(x,y):
                out['pairs']+=1
                assert surplus(y)<=surplus(x)
    for m in hi:
        top=[x for x in lo if absorbed(x,m)]
        bot=[y for y in lo if absorbed(m,y)]
        for x,y in product(top,bot):
            out['strict']+=1
            assert absorbed(x,y) and surplus(y)<surplus(x)
    return out

def main():
    example()
    total=Counter()
    for n in (1,2):
        for g in shapes(n):
            sub=check(g)
            print(g,dict(sub),flush=True)
            total+=sub
    print(dict(total))
if __name__=='__main__':main()
