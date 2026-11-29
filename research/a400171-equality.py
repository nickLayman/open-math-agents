"""Search D(k)=L(k) with exponents below their primes and bounded largest prime."""
from math import isqrt,prod
import sys

def run(limit):
    primes = [p for p in range(2,limit+1) if all(p%d for d in range(2,isqrt(p)+1))]
    last_bound=prod(primes)
    weights=[]
    w=1
    for p in primes:
        weights.append((w,pow(w,-1,p)))
        w*=p
    nodes=0
    hits=[]
    def visit(i,k,d,l,squarefree):
        nonlocal nodes
        # As e_p ranges from 0 to p-1, the full logarithm ranges from 0 to last_bound-1.
        if d>=last_bound: return
        nodes+=1
        for j in range(i,len(primes)):
            p=primes[j]
            w,winv=weights[j]
            # When e=1, p does not divide D(k). When e>=2 it does.
            # Every subsequent log-weight is divisible by p.
            forced=(-l*winv)%p
            for e in ([1] if forced!=1 else [])+([forced] if forced>=2 else []):
                t=p**(e-1)
                new_d=t*(p*d+e*k)
                new_l=l+e*w
                new_k=k*p*t
                sq=squarefree and e==1
                if new_d==new_l:
                    hits.append((new_k,sq))
                    if not sq: print('COUNTEREXAMPLE',new_k,flush=True)
                visit(j+1,new_k,new_d,new_l,sq)
    visit(0,1,0,0,True)
    print('largest prime <=',limit,'prefixes visited',nodes,'equalities',sorted(hits),flush=True)

if __name__=='__main__': run(int(sys.argv[1]))
