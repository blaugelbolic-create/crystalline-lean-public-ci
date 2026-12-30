"""Extract pinned public proof statements and complete mechanism proof blocks.
No proof status inferred from comments or missing definitions."""
import sys,re,urllib.request,hashlib
from pathlib import Path
sys.path.insert(0,str(Path(__file__).parent.parent/'v029_joint_neighborhood'))
from check import packet,URL
with urllib.request.urlopen(URL,timeout=90) as f:raw=f.read()
src,meta=packet(raw.decode('utf-8'),'text',True)
chunks=src.decode().split(chr(30))
print("PIN",URL,"SOURCE_SHA256",hashlib.sha256(raw).hexdigest(),"packet",meta,flush=True)
# Match complete declarations, not just signature excerpts. Also capture their enclosing section and index.
keys=['bfun_continuous','cor63','cor63_limit','cor63_endpoint','bpLit','eiLit','distinct_bound','checked_bound','sound','soundness','endpt','endpoint','stepG','stepWindow','wd','W16','W16_succ','cval_eq','Facts','toBase','toProgramme','locRow','locEntry','locG','locH','H','lVec','locP','monoK','factorVal','fac0','fcl','check','check_zero','matrix_ineq_i_aux','Mterm_zero','window','intervalWindow','box','rect','rectWindow','Wof','windowOf','windows','windowC','wC','Wc','certWindow','mkWindow','toWindow','cvalC','fcl','sd','fEval','factor16','windowOf','winOf','wmk','Dof','Mterm','Mterm_psd','Mfull_sub_psd','Mo_psd_of','loc_trace_bound_gen','phiW','cvec','kW','Window','boxWin','hatWin','windowC','wfun','windowOf','W','winVal','wEval','fourier','ft','wf','eval','vval','h','h_ge_one','kap1','kap1_ge_one','Dsc','Regular','meanSq','pointwise_lower','Mo','Mfull','Mfull_err','ccStar','Gmat','locForm','Emat','lambdaGamma','quad','Mzero','zeroTerm','Mpos','Mzero_sum','Msum','winFT','windowFT','bfun','bfun_continuous','lower','lower_le','eval','h','h_ge_one','loc_smooth_mixed','main_estimate','loc_smooth_mixed','loc_mixed','G2','avg','cw','Dsc','dsc','locMeanSq','locEval','locKernel','locTerm','locSum','locQuad','locWeight','LGram','locGram','LocM','InputsM','MomentNonneg','classInd','classMu','locOf','locP','locB','lVec','locRowC','localSum','kap1_ge_one','cor63_fixed','mean_sq','G2_mean','gramNorm','Gram','locPair','cvalC','fEval','factor16']
decl=re.compile(r'^(?:(?:private|noncomputable|protected|opaque) )*(?:def|theorem|lemma|structure|class|abbrev|axiom|instance)\s+([^\s(:{]+)',re.M)
out=[]
for ix,chunk in enumerate(chunks):
    ds=list(decl.finditer(chunk))
    for j,d in enumerate(ds):
        name=d.group(1).split('.')[-1]
        if name in keys or ('loc' in name.lower() and any(k in name.lower() for k in ('smooth','mixed','pair','neigh','sum','offdiag','diag','error','weight','kernel'))):
            end=ds[j+1].start() if j+1<len(ds) else len(chunk)
            frag=chunk[d.start():end]
            if len(frag)>35000:frag=frag[:35000]+'\n[TRUNCATED]\n'
            out.append((ix,name,frag))
# Print complete important blocks first; artifact retains all matches.
priority=['bfun_continuous','cor63','cor63_limit','cor63_endpoint','bpLit','eiLit','distinct_bound','checked_bound','sound','soundness','endpt','endpoint','stepG','stepWindow','wd','W16','W16_succ','cval_eq','Facts','toBase','toProgramme','locRow','locEntry','locG','locH','H','lVec','locP','monoK','factorVal','fac0','fcl','check','check_zero','matrix_ineq_i_aux','Mterm_zero','window','intervalWindow','box','rect','rectWindow','Wof','windowOf','windows','windowC','wC','Wc','certWindow','mkWindow','toWindow','cvalC','fcl','sd','fEval','factor16','winOf','wmk','Dof','Mterm','Mterm_psd','Mfull_sub_psd','Mo_psd_of','loc_trace_bound_gen','phiW','cvec','Window','boxWin','hatWin','windowC','wfun','windowOf','W','winVal','wEval','fourier','ft','wf','eval','vval','h','h_ge_one','kap1','kap1_ge_one','Dsc','Regular','meanSq','pointwise_lower','Mo','Mfull','Mfull_err','ccStar','Gmat','locForm','Emat','lambdaGamma','quad','Mzero','Mpos','Msum','winFT','windowFT','bfun','lower','lower_le','main_estimate','loc_smooth_mixed','loc_mixed','G2','avg','cw','dsc','LocM','InputsM','MomentNonneg','locKernel','locQuad','classInd','classMu','locP','lVec','locRowC','cor63_fixed']
for key in priority:
    for ix,name,frag in out:
        if name==key:
            print(f'\n=== {ix} {name} ===\n{frag}',flush=True)
print("EXTRACTED",len(out),[(ix,n,len(f)) for ix,n,f in out],flush=True)
Path("transfer_source.txt").write_text('\n'.join(f'\n=== {ix} {n} ===\n{f}' for ix,n,f in out))

# Narrow occurrence audit for the construction of windows and factor definitions.
for ix,chunk in enumerate(chunks):
    if ix not in (21,24,25):continue
    lines=chunk.splitlines()
    for i,line in enumerate(lines):
        if re.search(r'def .*(: Window|→ Window|Fin 41 → Window)|\.check \(|\bcvalC\b|\bwindowOf\b|\bWindow\.check\b|def check\b|def .*window',line) and not re.search(r'(have|simp|rw|apply|exact|unfold)',line.strip()[:12]):
            print('WINDOW_LINE',ix,i,'\\n'+'\\n'.join(lines[max(0,i-1):i+5]),flush=True)

for ix,chunk in enumerate(chunks):
    ds=list(decl.finditer(chunk))
    for j,d in enumerate(ds):
        name=d.group(1).split('.')[-1]
        if re.search(r'(endpoint|cor63|bfun|bound_spec|bpLit|eiLit|kappa|lower_bound|kappa_eq)',name,re.I):
            end=ds[j+1].start() if j+1<len(ds) else len(chunk)
            frag=chunk[d.start():end]
            if len(frag)<15000:print(f'ENDPOINT {ix} {name}\\n{frag}',flush=True)
