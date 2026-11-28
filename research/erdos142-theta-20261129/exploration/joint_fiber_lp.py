from fractions import Fraction as F
from itertools import product
import numpy as np,json,sys,time
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
P0=F(122951,100000);Q0=F(89181,100000);W0=F(10819,100000)
TAU1=F(39,128);TAU2=F(7,32)

def envelope(t,p=P0,q=Q0,w=W0):
    U=1-2*p*t;P=min(U,2*w+q-1+2*q*t);V=1-2*w-2*q*t;M=min(V,p-1+2*p*t)
    return [((1-V)/4,(1+P)/4),((-1-M)/4,(-1+U)/4)]

def domain(shift):
    arcs=envelope(F(0));out=[]
    for l,r in arcs:
        for j in range(-2,3):
            a,b=max(F(0),l+shift+j),min(F(1),r+shift+j)
            if a<b:out.append((a,b))
    return sorted(out)

def run(n=48,eps=F(1,10000000),tau1=TAU1,tau2=TAU2):
    e=envelope(F(0));J=[(a+tau2,b+tau2)for a,b in e]
    assert all(-F(1,2)<=a<b<=F(1,2)for a,b in J)
    A=domain(tau1)
    low=[];up=[]
    for a,b in A:
        for i in range(2*n):
            l,r=max(a,F(i,2*n)),min(b,F(i+1,2*n))
            if l+eps<r-eps:
                if r<=F(1,2):low.append((l+eps,r-eps))
                elif l>=F(1,2) and r<F(3,4):up.append((l-F(1,2)+eps,r-F(1,2)-eps))
    names=['L','W','P','U','V','M'];counts={k:len(low)if k in['L','W']else len(up)for k in names}
    offs={};nv=0
    for k in names:offs[k]=nv;nv+=counts[k]
    rows=[];bs=[];obj=[0.]*nv
    def con(terms,b):
        r={}
        for k,i,c in terms:
            j=offs[k]+i;r[j]=r.get(j,0)+float(c)
        rows.append(r);bs.append(float(b))
    for i in range(len(low)):
        con([('L',i,1),('W',i,1)],1);con([('L',i,-1),('W',i,-1)],0)
    for i in range(len(up)):
        con([('P',i,1),('U',i,1),('V',i,2)],2)
        con([('P',i,1),('U',i,1),('M',i,2)],2)
        con([('P',i,-1),('V',i,-1)],0);con([('U',i,-1),('M',i,-1)],0)
    for i,(a,b)in enumerate(low):
        for j,(c,d)in enumerate(low):
            if j<i:continue
            for k,(u,v)in enumerate(up):
                if (a+c)/2<=v and(b+d)/2>=u:
                    for x in ['P','U']:con([('L',i,1),('L',j,1),(x,k,1)],1)
                    for x in ['V','M']:con([('W',i,1),('W',j,1),(x,k,1)],1)
    for i,(a,b)in enumerate(low):
        for j,(c,d)in enumerate(up):
            for k,(u,v)in enumerate(up):
                if F(1,4)+(a+c)/2<=v and F(1,4)+(b+d)/2>=u:
                    for x in ['V','M']:con([('P',j,1),('W',i,2),(x,k,2)],1)
                    for x in ['P','U']:con([('M',j,1),('L',i,2),(x,k,2)],1)
    aux=[]
    def intersection(i,lo,hi,target,width,label):
        nonlocal nv
        c,d=target;j=nv;nv+=1;obj.append(-float(width));aux.append((label,i,j))
        for const,terms in [(hi[0]-lo[0],[(hi[1],i,-hi[2]),(lo[1],i,lo[2])]),
             (hi[0]-c,[(hi[1],i,-hi[2])]),(d-lo[0],[(lo[1],i,lo[2])]),(d-c,[])]:
            r={j:1.}
            for k,ix,val in terms:
                idx=offs[k]+ix;r[idx]=r.get(idx,0)+float(val)
            rows.append(r);bs.append(float(const))
    for i,(a,b)in enumerate(low):
        for k,Jk in enumerate(J):intersection(i,(F(0),'L',-F(1,2)),(F(0),'W',F(1,2)),Jk,b-a,'low'+str(k))
    for i,(a,b)in enumerate(up):
        intersection(i,(F(1,4),'V',-F(1,4)),(F(1,4),'P',F(1,4)),J[0],b-a,'pos')
        intersection(i,(-F(1,4),'M',-F(1,4)),(-F(1,4),'U',F(1,4)),J[1],b-a,'neg')
    rr=[];cc=[];vs=[]
    for i,r in enumerate(rows):
        for j,v in r.items():
            if v:rr.append(i);cc.append(j);vs.append(v)
    mat=coo_matrix((vs,(rr,cc)),shape=(len(rows),nv)).tocsr()
    nb=sum(counts.values());bounds=[(-1,1)]*nb+[(0,None)]*(nv-nb)
    res=linprog(obj,A_ub=mat,b_ub=bs,bounds=bounds,method='highs',options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9})
    out={'success':res.success,'message':res.message,'n':n,'eps':str(eps),'variables':nv,'constraints':len(rows),'lower':[[str(x)for x in z]for z in low],'upper':[[str(x)for x in z]for z in up],'targets':[[str(x)for x in z]for z in J]}
    if res.success:
        out['area']=-res.fun;out['profiles']={k:res.x[offs[k]:offs[k]+counts[k]].tolist()for k in names};out['max_violation']=float(np.max(mat@res.x-np.array(bs)));out['aux']=[{'type':label,'index':i,'length':res.x[j]}for label,i,j in aux]
    return out

if __name__=='__main__':
    for n in [24,48,96,192]:
        start=time.time();r=run(n);print(n,r.get('area'),r['message'],r['variables'],r['constraints'],round(time.time()-start,3),flush=True)
        with open(f'/tmp/erdos142-theta-root/joint-fiber-lp-{n}.json','w')as f:json.dump(r,f,indent=2)
