from fractions import Fraction as F
import math, json

# Exact rational stress test of the real-part boundary comparisons.
count = 0
for eta in [F(1,4), F(1,5), F(1,8), F(1,100), F(1,1000)]:
    for U in [max(F(4),1/eta)*k for k in (1,2,7,31)]:
        D = 1/U
        for W in [U*F(k,16) for k in (1,2,4,8,15,16)]:
            for r in sorted(set([eta*F(k,80) for k in range(-80,81)] + [D,-D,(D+eta)/2])):
                if not -eta <= r <= eta:
                    continue
                tau = W*(1+r/eta)/2
                E = 2-(U+tau)*r
                assert 0 <= tau <= W
                assert E == 2-U*r-eta*W/4*((1+r/eta)**2-(eta**2-r**2)/eta**2)
                if r <= D:
                    assert E >= 0 and U*(D-r) <= E
                    assert 2+2*eta*U <= U
                else:
                    assert (U+W)*(D-r) <= E
                    assert -U*(F(1,4)+r) <= E
                    assert eta*(2*U+2*U) <= U
                count += 1

def nthroot(N,n):
    if N < 2: return N
    x = 1 << ((N.bit_length()+n-1)//n)
    while True:
        y = ((n-1)*x + N//pow(x,n-1))//n
        if y >= x:
            assert pow(x,n) <= N < pow(x+1,n)
            return x
        x = y

def floor_log3(s):
    c=0
    while s>=3:
        s//=3; c+=1
    return c

results=[]
for N0 in (18480,18480*13,18480*1024):
    for e in (20,100,500,2000,10000):
        s=22*e
        c=floor_log3(s)+5
        A=N0*3**c
        Q=(1<<s)//(A+2)
        B=324*s
        n=max(3,round(math.sqrt(2*math.log(Q)/math.log(B))))
        M=nthroot(Q,n)//B
        if M<1: continue
        assert (A+2)*pow(B*M,n) <= 1<<s
        assert Q < pow(B*(M+1),n)
        # Exact digit feasibility; logarithmic diagnostics are not proof.
        logT=c*math.log(3)+s*math.log(2)
        logM=math.log(M)
        logQ=math.log(Q)
        logloss=logT-(n-2)*logM+math.log(n)
        floorcorr=logQ/n-math.log(B)-logM
        assert floorcorr >= -1e-10
        rhs=n*math.log(B)+2*logQ/n+math.log(n)+(logT-logQ)-2*math.log(B)+(n-2)*floorcorr
        assert abs(rhs-logloss) <= 1e-8*max(1,abs(logloss))
        y=2*e*math.log(2)
        results.append({'N0':N0,'s':s,'n':n,'normalized_upper_loss':round(logloss/math.sqrt(y*math.log(y)),8)})
assert count==19500 and len(results)==15
print(json.dumps({'exact_boundary_checks':count,'digit_cases':len(results),'samples':results,'limiting_coefficient':2*math.sqrt(22),'status':'numerical_regression_not_proof'},indent=2))
