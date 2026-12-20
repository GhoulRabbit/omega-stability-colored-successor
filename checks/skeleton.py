"""Exhaust all schedules of five consecutive splits and count binary words directly."""
from itertools import product
from collections import Counter

def paths(choices):
    leaves=['']
    for i in choices:
        selected=leaves[i]
        leaves=[w+'0' for w in leaves]+[selected+'1']
    return leaves

def formula(gaps,n):
    if n<=3:return 2**n
    return 2*n+3+sum(max(0,n-g+2)+2*max(0,n-g+1) for g in gaps)-2*sum(max(0,n-g-h+2) for g,h in zip(gaps,gaps[1:]))

def words(gaps,ys,N):
    vals=[set() for _ in range(N+1)]
    words=['0','101','111']+[''.join('1'+y+'1'+'0'*(g-3) for y,g in zip(ys0,[*gaps,3])) for ys0 in ys]
    for w in words:
        s='0'*N+w+'0'*N
        for n in range(1,N+1):
            vals[n].update(s[i:i+n] for i in range(len(s)-n+1))
    return vals

def main():
    total=Counter()
    for sched in product(*(range(r+1) for r in range(5))):
        Y=paths(sched)
        for mask in product([0,1],repeat=5):
            assert len({tuple(a for a,b in zip(w,mask) if b) for w in Y})==1+sum(mask)
            total['projections']+=1
        for gaps in [(8,16,32,64),(8,19,39,79)]:
            N=123
            assert 2*gaps[-1]>N+2
            v=words(gaps,Y,N)
            for n in range(1,N+1):
                assert formula(gaps,n)==len(v[n]),(sched,gaps,n,len(v[n]))
                total['lengths']+=1
            total['examples']+=1
        total['schedules']+=1
    print(dict(total))

if __name__=='__main__':main()
