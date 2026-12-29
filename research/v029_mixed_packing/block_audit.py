"""Independently recover original class/localizer factor placement and scaling."""
import urllib.request,re,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).parent.parent/"v029_joint_neighborhood"))
from check import packet,URL
with urllib.request.urlopen(URL,timeout=90) as f:s=f.read().decode()
src,_=packet(s,"text",True);ch=src.decode().split(chr(30))
for ci,c in enumerate(ch):
    lines=c.splitlines()
    for i,line in enumerate(lines):
        if re.search(r'^\s*(?:private |noncomputable )*(?:def|theorem|lemma)\s+(?:classInd|classMu|classA|locB|locH|Hloc|locHEntry|lVec|lVec2|loc2Block|loc2Groups|loc2B|loc2|locRows|locRow|.*[Ll]oc2.*[Bb]lock|blocks|Hmat|Hblock|locOf|main_estimate|cor63_fixed)\b',line) and not re.search(r'loc2_r\d+',line):
            print("SRC",ci,i+1,"\n"+"\n".join(lines[i:i+35]))
        elif ("loc2" in line and "Block" in line and len(line)<800) or ("def DL" in line or "def Sloc" in line):
            print("DATA",ci,i+1,line)

print("=== REST ROW AND COMPLETE LOCALIZER ASSEMBLY ===")
for ci,chunk in enumerate(ch):
    lines=chunk.splitlines()
    for i,line in enumerate(lines):
        if re.search(r'def\s+(?:loc2_rest|lRows|lrow|rowsFrom|H|Hmat|HW|Hpsd|locH|xLoc)\b',line) and ci in [5,6,24,25]:
            print("COMPLETE",ci,i+1,"\n"+"\n".join(lines[i:i+35]))
loc=next(x for x in ch if x.startswith("section Src_Distinct67_WPF_Data_Rowsloc2"))
assert re.search(r'def\s+loc2_rest\s*:[^=]+:=\s*\[\]',loc), "unparsed rest rows: no transfer claim"
print("PASS loc2_rest empty; groups cover the complete loc2 factor")
