"""Find permanent obstructions and exhaust all earlier prime cutoffs for m <= 25.

For squarefree k write P(q)=m*k, where P(q) is the primorial through the
largest prime q of k. At a retained prime p the derivative of k is nonzero
mod p. If L(P(p)) equals L(m) mod p, L(k) vanishes mod p at every cutoff
q >= p. The compiled theorem A400171.omitted_obstruction proves this step.
"""
from math import isqrt, prod

def prime_list(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes(len(sieve[p*p::p]))
    return [p for p in range(2, limit + 1) if sieve[p]]

def check():
    primes = prime_list(55609)
    weights = {}
    weight = 1
    for p in (q for q in primes if q <= 25):
        weights[p] = weight
        weight *= p
    pending = {}
    for m in range(1,26):
        factors = [p for p in weights if m % p == 0]
        if prod(factors) == m:
            pending[m] = (sum(weights[p] for p in factors), sum(m//p for p in factors))
    blockers = {}
    hits = []
    P, D, L = 1, 0, 0
    for q in primes:
        D, L, P = q*D+P, L+P, q*P
        for m,(log_m,der_m) in list(pending.items()):
            if m % q != 0 and L % q == log_m % q:
                blockers[m] = q
                del pending[m]
                continue
            if P % m or m % q == 0:
                continue
            k = P//m
            if k <= 1:
                continue
            den = m*(L-log_m)
            num = D-k*der_m
            assert den > 0 and num >= 0
            if num % den == 0:
                hits.append((m,q,k,num//den))
    assert not pending, pending
    assert sorted(k for _,_,k,_ in hits) == [2,10,15,5005]
    assert all(quotient == 1 for *_,quotient in hits)
    print('omitted product -> obstruction prime:', sorted(blockers.items()))
    print('hits (omitted product, largest prime, term, quotient):', sorted(hits))

if __name__ == '__main__':
    check()
