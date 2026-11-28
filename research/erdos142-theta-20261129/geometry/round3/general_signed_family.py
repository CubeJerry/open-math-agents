"""Full signed minimum-of-affine family without breakpoint-order assumptions."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'round2'))
from polygon_extension import *


def full_signed(p,q,w):
    h=(1-w)/(p+q)
    assert 0<=p<=2 and 0<=q<=2 and 0<=w<=1 and 0<=h<=F(1,2)
    lo=[(F(0),-F(1,2)),(F(1,2),-F(1,2)),(F(1,2),F(1,2)),(F(0),F(1,2))]
    lo=clip(lo,-p,-2,0);lo=clip(lo,-q,2,w);lo=clip(lo,p,2,1)
    base=[(F(0),-F(1,2)),(h,-F(1,2)),(h,F(1,2)),(F(0),F(1,2))]
    pos=clip(base,2*p,4,2);pos=clip(pos,-2*q,4,2*w+q)
    pos=clip(pos,2*q,-4,-2*w);pos=clip(pos,q-p,-4,-w-q/2)
    neg=clip(base,2*p,4,0);neg=clip(neg,2*q,-4,2-2*w)
    neg=clip(neg,q-p,-4,2-w-q/2);neg=clip(neg,-2*p,-4,p)
    return [lo,shift(pos,F(1,2),0),shift(neg,F(1,2),0)]


if __name__=='__main__':
    from scipy.optimize import differential_evolution
    import json
    best={}
    def obj(x):
        global best
        p,q,w=[F(float(v)).limit_denominator(10**6)for v in x]
        if not p+q or 2*(1-w)>p+q:return 1
        T=full_signed(p,q,w);v=sum(map(area,T))
        if not best or float(v)>best['area']:
            best={'parameters':[str(z)for z in [p,q,w]],'area':float(v),'area_exact':str(v),'h':str((1-w)/(p+q))}
        return -float(v)
    opt=differential_evolution(obj,[(.001,2),(.001,2),(0,1)],seed=142,popsize=12,maxiter=100,tol=1e-10,polish=True)
    print(json.dumps(best,indent=2))
    Path(__file__).with_name('general-signed-optimum.json').write_text(json.dumps(best,indent=2)+'\n')
