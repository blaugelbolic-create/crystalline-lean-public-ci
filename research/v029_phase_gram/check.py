"""Exact coefficient audit for the phase-Gram argument; no asymptotic inference from tests."""
import sys, urllib.request, re, json, hashlib
from fractions import Fraction as Q
from pathlib import Path
sys.path.insert(0,str(Path(__file__).parent.parent/"v029_joint_neighborhood"))
from check import packet, read_factors, rank, URL
import numpy as np
with urllib.request.urlopen(URL, timeout=90) as f: original=f.read()
s=original.decode()
src,_=packet(s,"text",True);raw,_=packet(s,"bits",False);tab,_=packet(s,"tables",True)
ch=src.decode().split(chr(30))
loc=next(x for x in ch if x.startswith("section Src_Distinct67_WPF_Data_Rowsloc2"))
refs={int(i):int(j) for i,j in re.findall(r"def loc2_r(\d+) : Nat := §(\d+)§",loc)}
groups=[]
for lo,a,b,rowtext in re.findall(r"⟨\(nat_lit (\d+)\), \[⟨false, \(nat_lit (\d+)\), \(nat_lit (\d+)\)⟩\], \[([^\]]+)\]⟩",loc):
    rr=[int(i) for i in re.findall(r"loc2_r(\d+)",rowtext)]
    if rr: groups.append((int(lo),int(a),int(b),rr))
assert len(groups)==69 and groups[0]==(0,0,0,list(range(40)))
A,wid,meta=read_factors(tab,raw,refs[0]-5,refs[719]-5)
assert A.shape==(720,104)
assert all(wid[lo+j]%2==0 and wid[lo+j]<40 for lo,_,_,rr in groups[1:] for j in range(len(rr)))
odd=[j for j,w in enumerate(wid) if w%2]
a=A[wid.index(40)].tolist()
b=[A[i].tolist() for i in odd]
def dot(u,v):return sum(x*y for x,y in zip(u,v))
aa=dot(a,a); assert aa>0
projected_trace=sum(Q(dot(r,r)*aa-dot(r,a)**2,aa*2**64) for r in b)
assert projected_trace>0
# Conservative phase-Gram probability estimate. h_L = sinc^2(pi*x/L)/L.
# Frobenius variance: 40*1/(6L^2)+2 sum (40-j)*(2j/(120L)).
L=2**20
variance=Q(40,6*L*L)+sum(Q(4*(40-j)*j,120*L) for j in range(1,40))
bad=4*variance
# pi^4<100; D(y) <= pi^2/4 * S_0,2(y), E S_0,2^2=25/24.
# E D^2 < 7; Pbad < d2^2/7 ensures at least d2/2 good double sites.
d=Q(3539,25000)
assert bad<d*d/7,(float(bad),float(d*d/7))
# ||P(x)||^2/(4pi^2 x^2) >= h_L(x-offset)*||P(x)||^2/(8L+8pi^2/L).
# Good Gram >= 1/2, denominator < 9L for L>=9.
bound=d*projected_trace/(36*L)
report={"pin":URL,"original_sha256":hashlib.sha256(original).hexdigest(),
"projected_trace":str(projected_trace),"projected_trace_float":float(projected_trace),"L":L,"frobenius_variance":str(variance),"bad_fraction_bound":float(bad),"d2_lower":float(d),"conditional_slack_lower":str(bound),"conditional_slack_lower_float":float(bound),
"scope":"Coefficient and rational-constant verification only. Analytic transfer requires short-law moments and common localizer identity."}
print(json.dumps(report,indent=2))
Path("phase_gram_result.json").write_text(json.dumps(report,indent=2))

# Show the actual mathematical interfaces, not only packed coefficient facts.
for ci,chunk in enumerate(ch):
    lines=chunk.splitlines()
    for i,line in enumerate(lines):
        if re.search(r'^\s*(?:private )?(?:def|theorem|lemma)\s+(?:stepG|Mo|ccStar|Mfull|[^ ]*loc2[^ ]*|[^ ]*cor63[^ ]*)\b',line) and not re.search(r'loc2_r\d+',line):
            print("SOURCE",ci,i+1,"\n"+"\n".join(lines[i:i+12]))

print("=== ORIGINAL FIXED COROLLARY ===")
print("\n".join(ch[24].splitlines()[8604:8652]))
print("=== ORIGINAL LOCALIZER ERROR / BOUND INTERFACES ===")
for ci in [21,22,23,24,31]:
    lines=ch[ci].splitlines()
    for i,line in enumerate(lines):
        if re.search(r'^\s*(?:private )?(?:def|theorem|lemma)\s+[^ ]*(?:locForm|locSlack|localiz|Mfull|Mo_sub|Mo_eq|mfull|locBlock)[^ ]*\b',line):
            print("SRC",ci,i+1,"\n"+"\n".join(lines[i:i+17]))

print("GROUP KEYS",[(lo,a,b,len(rr)) for lo,a,b,rr in groups])
# Locate the exact evaluator and its dependence on common letters/detectors.
for ci,chunk in enumerate(ch):
    lines=chunk.splitlines()
    for i,line in enumerate(lines):
        if re.search(r'^\s*(?:private )?(?:def|theorem|lemma|structure|inductive)\s+[^ ]*(?:LGroup|LocGroup|LocBlock|locBlock|locTerm|locValue|locEval|evalLoc|locMon|LMon|monVal|main_estimate|loc_estimate|loc_local|Letter|MonKey|RowKey|SpecZ)[^ ]*\b',line):
            if re.search(r'loc2_r\d+|loc3_r\d+|blockOK|blockOut|data|meta|eqL|checkStatic|mkLoc',line):continue
            print("SRC",ci,i+1,"\n"+"\n".join(lines[i:i+18]))

print("=== MONOMIAL CODE DEFINITIONS ===")
for ci,chunk in enumerate(ch):
    lines=chunk.splitlines()
    for i,line in enumerate(lines):
        if re.search(r'^\s*(?:private )?(?:def|theorem|lemma|structure|inductive)\s+[^ ]*(?:mono|expVec|expOf|decode|polyOf|valMon|wordOf|lVec|lX|locX|groupX)[^ ]*\b',line) and re.search(r'257|uA|uC|\.a\b|\.b\b|\.pow|\.eval|star|mono|Mono|group|Group',line):
            if ci in [25,31,24] and not re.search(r'Lit|check|_eq|_ok|_len|_pos|_regular|_mem',line):
                print("MONO",ci,i+1,"\n"+"\n".join(lines[i:i+16]))

print("=== XSQ / MOMENT BUDGET AND CONJUGACY ===")
for ci,chunk in enumerate(ch):
    lines=chunk.splitlines()
    for i,line in enumerate(lines):
        if re.search(r'^\s*(?:private )?(?:def|theorem|lemma|structure|inductive)\s+[^ ]*(?:xsq|meanSq|fEval|pairEval|SPoly.eval|FPoly.eval|loc_mixed|locMixed|kd|locP|locVec)[^ ]*\b',line) and ci in [24,25,30,31]:
            if re.search(r'_eq|_ok|_len|_pos|_regular|_mem',line) and not re.search(r'kd|FPoly.eval|loc_mixed',line):continue
            print("BUDGET",ci,i+1,"\n"+"\n".join(lines[i:i+18]))

print("=== ANALYTIC PAIRING AND FACTOR POLYNOMIALS ===")
for ci,chunk in enumerate(ch):
    lines=chunk.splitlines()
    for i,line in enumerate(lines):
        if re.search(r'^\s*(?:private )?(?:def|theorem|lemma)\s+(?:pairing|pairingTerm|pairingFactor|factorPoly|factorVal|factorK|fpL|fpSpec|kd|hat|locRow|xLoc|\.factorPoly)\b',line):
            print("PAIR",ci,i+1,"\n"+"\n".join(lines[i:i+25]))

print("=== FACTOR ASSIGNMENT / PAIRTERMS ===")
for ci,chunk in enumerate(ch):
    lines=chunk.splitlines()
    for i,line in enumerate(lines):
        if (re.search(r'\bfactor\s*:=|def\s+(?:pairTerm|pairT1|pairT2|kd|.*[Ff]actor.*)\b',line) and ci in [20,24,25,30,31] and len(line)<500):
            print("ASSIGN",ci,i+1,"\n"+"\n".join(lines[max(0,i-2):i+14]))

print("=== FACTOR BASIS COEFFICIENTS ===")
for ci,chunk in enumerate(ch):
    lines=chunk.splitlines()
    for i,line in enumerate(lines):
        if re.search(r'^\s*(?:private |noncomputable )*def\s+(?:fcl|fac0|linPoly|flen16|.*[Ff]ac[Ll]in.*)\b',line):
            print("BASIS",ci,i+1,"\n"+"\n".join(lines[i:i+35]))

print("=== NORMALIZATION AND NUMERIC MOMENT TABLES ===")
for ci,chunk in enumerate(ch):
    lines=chunk.splitlines()
    for i,line in enumerate(lines):
        if re.search(r'^\s*(?:private |noncomputable |abbrev )*def\s+(?:Rd|sd|dyN|O|OV|OZ|rawKeys|Oraw|Odiag|DMat|Mtap|RdLit|sdLit|rawCoord|coordRaw)\b',line):
            print("TABLE",ci,i+1,"\n"+"\n".join(lines[i:i+15])[:6000])

print("=== LOCAL FORM ERROR AND EXACT TRANSFER ===")
for ci,chunk in enumerate(ch):
    lines=chunk.splitlines()
    for i,line in enumerate(lines):
        if re.search(r'loc_mixed\s*:=|loc_mixed\s*:|^\s*(?:private )?(?:def|theorem|lemma)\s+[^ ]*(?:loc_mixed|locMixed|err.*[Ll]oc|loc.*[Ee]rr|classInd|G2|locNonneg)[^ ]*\b',line) and ci in [21,24,30,31]:
            print("TRANSFER",ci,i+1,"\n"+"\n".join(lines[max(0,i-2):i+25]))

print("=== LOC_SMOOTH_MIXED PROOF ===")
for ci,chunk in enumerate(ch):
    lines=chunk.splitlines()
    for i,line in enumerate(lines):
        if re.search(r'^\s*(?:private )?(?:theorem|lemma)\s+(?:loc_smooth_mixed|loc_smooth|loc_smooth_mixed_aux)\b',line):
            print("PROOF",ci,i+1,"\n"+"\n".join(lines[i:i+100]))

print("=== LOC_SMOOTH_MIXED LAST INEQUALITIES ===")
for ci,chunk in enumerate(ch):
    lines=chunk.splitlines()
    for i,line in enumerate(lines):
        if re.search(r'^theorem loc_smooth_mixed\b',line):
            # exact source theorem until following theorem or end.
            end=next((k for k in range(i+1,len(lines)) if re.match(r'^(?:theorem|def|structure|end)\s',lines[k])),len(lines))
            print("END",ci,i+1,end,"\n"+"\n".join(lines[max(i,end-130):end]))

print("=== HEIGHT WEIGHT NORMALIZATION ===")
for ci,chunk in enumerate(ch):
    lines=chunk.splitlines()
    for i,line in enumerate(lines):
        if re.search(r'^\s*(?:private |noncomputable )*(?:def|theorem|lemma|structure)\s+(?:cw|Dsc|HeightWeight|Weight|DistinctBound|classInd|classMu|kap1_ge_one)\b',line):
            print("WEIGHT",ci,i+1,"\n"+"\n".join(lines[i:i+27]))
