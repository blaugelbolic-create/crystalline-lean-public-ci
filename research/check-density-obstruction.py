from itertools import combinations
from fractions import Fraction
from math import gcd
checks=0
# Test full congruence coset and exact fiber cardinality using integer residues.
for N0 in (18480,18480*2,18480*8):
    v=(N0&-N0).bit_length()-1
    for s in (v, v+1, v+5, v+8):
        c=5
        a=s
        while a>=3: a//=3; c+=1
        A=N0*3**c
        Q=2**(s+1-v); F=2**(v-1)
        fibers={}
        for j in range(2**s):
            u=(A*j-1)%(A*2**s)
            assert gcd(u,A*2**s)==1
            r=u%(2**(s+1))
            fibers[r]=fibers.get(r,0)+1
        assert len(fibers)==Q and set(fibers.values())=={F}
        z=1+2**v; mod=2**(s+1)
        assert set((-pow(z,e,mod))%mod for e in range(Q))==set(fibers)
        checks+=1
# Exhaustive small cyclic sets: all universally admissible sets must
# satisfy the interval bound and ordinary 3-AP-free property.
admissible=0
for Q in (4,8,12,16):
    for B in (2,3,4,7):
        if B>=Q: continue
        bad=[]
        for a,b,c in combinations(range(Q),3):
            if any(((v-u)*j-(w-u)*i)%Q==0
                   for u,v,w in ((a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a))
                   for j in range(2,B+1) for i in range(1,j)):
                bad.append((1<<a)|(1<<b)|(1<<c))
        for mask in range(1<<Q):
            if mask.bit_count()>2*Q//(B+1):
                # Any oversized set has a triple in a cyclic window.
                assert any((mask & sum(1<<((u+j)%Q) for j in range(B+1))).bit_count()>=3
                           for u in range(Q))
                continue
            if any(mask & m == m for m in bad): continue
            admissible+=1
            assert all((mask & sum(1<<((u+j)%Q) for j in range(B+1))).bit_count()<=2
                       for u in range(Q))
            assert all(not(mask>>a&1 and mask>>(a+d)&1 and mask>>(a+2*d)&1)
                       for a in range(Q) for d in range(1,(Q-a+1)//2))
print(f"Exact coset/fiber cases: {checks}; small cyclic admissible sets: {admissible}.")
# Check prime-specific arithmetic necessary condition for odd powers
# without relying on primality: it is true for every candidate unit.
arc_count=0
for s in (8,16,32,64,100):
    c=5; a=s
    while a>=3: a//=3; c+=1
    mod=16*3**c
    for p in range(3,5000,2):
        for e in range(1,s,2):
            if pow(-p,e,mod)==1:
                assert (p+1)%16==0 and (p+1)%243==0
                arc_count+=1
print(f"Odd-power congruence checks with actual solutions: {arc_count}.")
print("Finite falsification tests only; not a proof of density optimality.")
