"""Independent finite checks for the rotation construction. Python 3.10+."""
from fractions import Fraction as F
from itertools import product, pairwise
from functools import cache
from collections import Counter


@cache
def orbit(alpha, n):
    """Direct cyclic windows, no inference from the Farey interval."""
    a, q = alpha.as_integer_ratio()
    w = ''.join(str(((j+1)*a)//q - (j*a)//q) for j in range(q))
    v = w * (n//q + 2)
    return frozenset(v[i:i+n] for i in range(q))


def cuts(alpha, n):
    """Use distinct intercept cuts. Works also when the period is enormous."""
    a, q = alpha.as_integer_ratio()
    return frozenset(''.join(str(((i+1)*a+t)//q - (i*a+t)//q) for i in range(n))
                     for t in {(-j*a) % q for j in range(n+1)})


def mesh(n):
    return sorted({F(i,r) for r in range(1,n+1) for i in range(r+1)})


def farey(totals):
    for n in range(1,25):
        for x in mesh(2*n):
            assert cuts(x,n)==orbit(x,n)
            assert len(orbit(x,n))==min(x.denominator,n+1)
            totals['rotation_languages']+=1
        for a,b in pairwise(mesh(n)):
            samples=[(a+2*b)/3, (a+b)/2, (2*a+b)/3]
            X,Y,Z=[orbit(x,n) for x in samples]
            assert len(X)==n+1 and X==Y==Z
            totals['farey_cells']+=1


def shrink(ab, n):
    a,b=ab
    return a,a+min((b-a)/2,F(1,n*a.denominator))


def sample(ab):
    return (ab[0]+ab[1])/2


@cache
def query(alpha, n):
    return cuts(alpha,n)


def schedule(labels, totals):
    """Follow all finite streams of bounded length. h(n) = n here."""
    active=[(F(0),F(1))]
    retired=[]
    snapshots=[]
    N=0
    for s, label in enumerate(labels):
        target=(label+1)//2
        L=N+1
        for (_,b),(a,_) in pairwise(sorted(active)):
            assert a>b
            L=max(L, int(2/(a-b))+1)
        small=[shrink(x,L) for x in active]
        retired.extend(map(sample,small[target:]))
        T=sum(a.denominator for a in retired)
        N=max(L+1,(s+1)*(target+T)+1)
        new=[shrink(x,N) for x in small[:target]]
        extra=target-len(new)
        if extra:
            a,b=new[0]
            q=(b-a)/(2*extra+1)
            new[0]=a,a+q
            new.extend((a+2*j*q,a+(2*j+1)*q) for j in range(1,extra+1))
        if label%2:
            new[-1]=sample(new[-1]),new[-1][1]

        for i,ab in enumerate(new[:len(active)]):
            assert active[i][0]<=ab[0]<ab[1]<active[i][1]
            assert (ab[0]>active[i][0])==(i==target-1 and label%2==1)
        active=new
        checks=[*range(1,min(18,N)+1)]
        if N<100: checks.append(N)
        snapshots.append((retired+[sample(x) for x in active],checks))
        totals['stages']+=1
    end=snapshots[-1][0]
    b=(max(labels)+1)//2
    for points,checks in snapshots:
        for n in checks:
            X=frozenset().union(*(query(u,n) for u in points))
            Y=frozenset().union(*(query(u,n) for u in end))
            assert X==Y and len(Y)<=(b+1)*n
            if b==1: assert len(Y)==n+1
            totals['persistence_comparisons']+=1


def main():
    totals=Counter()
    farey(totals)
    for labels in product(range(1,3), range(1,5), *[range(1,7)]*3):
        schedule(labels,totals)
        totals['streams']+=1
    print(dict(totals))


if __name__ == '__main__':
    main()
