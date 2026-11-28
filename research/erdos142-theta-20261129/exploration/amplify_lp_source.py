from fractions import Fraction as F
from pathlib import Path
import numpy as np,json,math,time,hashlib
p,q,w=F(122951,100000),F(89181,100000),F(10819,100000)
r=p+q;base=F(206427919027,678822400000);c0=(p+q/2+w)/4
path=Path('/tmp/erdos142-theta-root/lp-source-certificate.json');source=json.loads(path.read_text());rects=[tuple(map(F,x))for x in source['rectangles']]
arr=np.array([[float(x)for x in row]for row in rects]);step=F(1,4000);count=48

def envelope(a,b):return[(w/2+q*b/2,w/2+q/4+q*a/2),(-p/4-p*a/2,-p*b/2)]
def choices(mid):return[F(0),q*mid/2,-p*mid/2,(q-p)*mid/4]
def length(a,b,E):return sum(max(F(0),min(b,d)-max(a,c))for c,d in E)
def exact_area(E,dx,dy):return sum(length(x0+dx,x1+dx,E)*length(y0+dy,y1+dy,E)for x0,x1,y0,y1 in rects)
def flens(lo,hi,E):return sum(np.maximum(0,np.minimum(hi,float(d))-np.maximum(lo,float(c)))for c,d in E)
start=time.time();kept=[];gain=F(0);prefactor=F(1)
for i in range(count):
    a=i*step;b=(i+1)*step;mid=(a+b)/2;E=envelope(a,b);sh=choices(mid);cbar=c0+r*mid/4;common_single=c0+r*a/4-p*step/2
    xl=[flens(arr[:,0]+float(d),arr[:,1]+float(d),E)for d in sh];yl=[flens(arr[:,2]+float(d),arr[:,3]+float(d),E)for d in sh]
    best=max((float(np.dot(xl[u],yl[v])),u,v)for u in range(4)for v in range(4))
    if best[0]>float(cbar**2)+1e-12:
        _,u,v=best;J=exact_area(E,sh[u],sh[v]);qlow=F(math.floor(math.sqrt(float(J))*10**9),10**9)
        while qlow**2>=J:qlow-=F(1,10**9)
        assert qlow>0 and qlow**2<J
        if qlow>cbar:
            gain+=step*(qlow-cbar);prefactor*=common_single/qlow
            kept.append({'index':i,'lower':str(a),'upper':str(b),'shift_x':str(sh[u]),'shift_y':str(sh[v]),'joint_area':str(J),'sqrt_lower_bound':str(qlow),'sqrt_margin':str(J-qlow**2),'mean_old_capacity':str(cbar),'common_single_capacity':str(common_single),'base_gain':str(step*(qlow-cbar))})
            print('BIN',i,'J',float(J),'q',float(qlow),'cbar',float(cbar),'total base gain',float(gain),flush=True)
B=base+gain
assert B>F(3041,10000)
target=F(math.floor(float(B)*10**8)-1,10**8)
assert target<B and 0<17-28*target and(17-28*target)**2<72
out={'status':'exact rational multi-bin amplification data','source_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'outer_parameters':list(map(str,[p,q,w])),'source_rectangles':len(rects),'step':str(step),'screened_bin_count':count,'selected_bin_count':len(kept),'base_outer_area':str(base),'rational_base_gain':str(gain),'rational_effective_base':str(B),'rational_effective_base_decimal':float(B),'prefactor':str(prefactor),'prefactor_decimal':float(prefactor),'clean_rho_target':str(target),'clean_rho_target_decimal':float(target),'margin_to_clean_target':str(B-target),'constant_threshold_at_target':2*math.sqrt(math.log(1/float(target))),'bins':kept}
Path('/tmp/erdos142-theta-root/amplified-lp-source-certificate.json').write_text(json.dumps(out,indent=2)+'\n')
print('RESULT',{k:v for k,v in out.items()if k not in['bins','prefactor']},'seconds',round(time.time()-start,2),flush=True)
