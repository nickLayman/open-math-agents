"""Test precisely the squarefree inputs whose largest factor is at most the argument."""
from math import isqrt
import sys

def run(limit):
    # M is the product of primes omitted below the largest prime q.
    # D(k) <= k * sum(1/p, p<=q), and L(k) >= primorial(q-1).
    # The harmonic sum up to q is <= 1 + floor(log_2(q)).
    cap = limit * (1 + limit.bit_length())
    least = list(range(cap + 1))
    for p in range(2, isqrt(cap) + 1):
        if least[p] == p:
            for n in range(p*p, cap+1, p):
                if least[n] == n:
                    least[n] = p
    primes = [q for q in range(2, limit+1) if least[q] == q]
    mul = 1
    der = log = 0
    weights = {}
    for p in primes:
        weights[p] = mul
        mul *= p
    # Cache the arithmetic derivative and log of all squarefree omission products.
    omissions = {1:(1,0,0)}
    for m in range(2,cap+1):
        p = least[m]
        n = m//p
        if p in weights and n % p != 0 and n in omissions:
            high,d,l = omissions[n]
            omissions[m] = max(high,p),p*d+n,l+weights[p]
    mul = 1
    tested = 0
    hits = []
    for q in primes:
        der,log = q*der+mul,log+mul
        mul *= q
        for m in range(1,der//weights[q]+1):
            entry = omissions.get(m)
            if entry is None or entry[0]>=q: continue
            _,dm,lm = entry
            k = mul//m
            # D(m*k) = m D(k) + k D(m)
            den = m*(log-lm)
            num = der-k*dm
            if num < den: continue
            tested += 1
            if num % den == 0:
                hits.append((q,m,num//den))
                if num != den: print('COUNTEREXAMPLE',k,q,m,num//den,flush=True)
    print('prime limit',limit,'primes',len(primes),'cases passing magnitude bound',tested,
          'hits (q, omitted product, quotient)',hits,flush=True)

if __name__ == '__main__':
    run(int(sys.argv[1]))
