"""Replay selected mathematical scripts offline against the exact upstream input."""
import argparse,hashlib,io,runpy,sys,urllib.request
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('--source',required=True,type=Path)
p.add_argument('script',type=Path)
p.add_argument('args',nargs=argparse.REMAINDER)
a=p.parse_args()
raw=a.source.read_bytes()
assert hashlib.sha256(raw).hexdigest()=="0da025d6566551886ec217c4c19f2c8335ae256cb6a81e5a0130c8b0d25c5784"
URL="https://raw.githubusercontent.com/josusanmartin/riemann/6c5798669c947e9f76fda4c888e5a3658e4a00c4/submissions/knausgard-rh-two-level-hats-distinct/proof/Solution.lean"
def local_open(url,*args,**kwargs):
    if getattr(url,'full_url',url)!=URL:
        raise RuntimeError("Unexpected network input in offline reproduction")
    return io.BytesIO(raw)
urllib.request.urlopen=local_open
sys.path.insert(0,str(a.script.resolve().parent));sys.argv=[str(a.script),*a.args]
runpy.run_path(str(a.script),run_name='__main__')
