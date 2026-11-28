from fractions import Fraction as F
from bisect import bisect_right
from itertools import product
import json,sys,time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

RHO=(17-6*np.sqrt(2))/28

def solve(lower,upper,n=8):
    def active(x,dom): return any(a<=x<=b for a,b in dom)
    def knots(dom,seeds):
        return sorted({a+(b-a)*F(i,n) for a,b in dom for i in range(n+1)}|{s for s in seeds if active(s,dom)})
    xs=knots(lower,[F(50,119)])
    ts=knots(upper,[F(12,119),F(19,119),F(25,119)])
    names=['L','W','P','U','V','M']; grids={k:(xs if k in ['L','W'] else ts) for k in names}
    domains={k:(lower if k in ['L','W'] else upper) for k in names}
    offsets={}; nv=0
    for k in names: offsets[k]=nv;nv+=len(grids[k])
    rows=[];bs=[]
    def add(row,k,x,c=1):
        g=grids[k];i=bisect_right(g,x)-1
        if i==len(g)-1 or (i>=0 and not active((g[i]+g[i+1])/2,domains[k])):i-=1
        assert i>=0 and g[i]<=x<=g[i+1] and active((g[i]+g[i+1])/2,domains[k]),(k,x,i)
        z=float((x-g[i])/(g[i+1]-g[i]));o=offsets[k]+i
        row[o]=row.get(o,0)+c*(1-z);row[o+1]=row.get(o+1,0)+c*z
    def constraint(terms,b):
        r={}
        for k,x,c in terms:add(r,k,x,c)
        rows.append(r);bs.append(b)
    for x in xs:
        constraint([('L',x,1),('W',x,1)],1)
        constraint([('L',x,-1),('W',x,-1)],0)
    for t in ts:
        constraint([('P',t,1),('U',t,1),('V',t,2)],2)
        constraint([('P',t,1),('U',t,1),('M',t,2)],2)
        constraint([('P',t,-1),('V',t,-1)],0)
        constraint([('U',t,-1),('M',t,-1)],0)
    def vertices(a,b,sums):
        return set(product(a,b))|{(x,s-x) for x in a for s in sums}|{(s-z,z) for z in b for s in sums}
    for a,c in vertices(xs,xs,[2*t for t in ts]):
        t=(a+c)/2
        if not(active(a,lower) and active(c,lower) and active(t,upper)):continue
        for k in ['P','U']:constraint([('L',a,1),('L',c,1),(k,t,1)],1)
        for k in ['V','M']:constraint([('W',a,1),('W',c,1),(k,t,1)],1)
    for a,c in vertices(xs,ts,[2*t-F(1,2) for t in ts]):
        t=F(1,4)+(a+c)/2
        if not(active(a,lower) and active(c,upper) and active(t,upper)):continue
        for k in ['V','M']:constraint([('P',c,1),('W',a,2),(k,t,2)],1)
        for k in ['P','U']:constraint([('M',c,1),('L',a,2),(k,t,2)],1)
    obj=np.zeros(nv)
    for k in names:
        g=grids[k];factor=2 if k in ['L','W'] else 4
        for i,(a,b) in enumerate(zip(g,g[1:])):
            if active((a+b)/2,domains[k]):
                w=float(b-a)/(2*factor);obj[offsets[k]+i]-=w;obj[offsets[k]+i+1]-=w
    rr=[];cc=[];vv=[]
    for i,r in enumerate(rows):
        for j,v in r.items():
            if v:rr.append(i);cc.append(j);vv.append(v)
    A=coo_matrix((vv,(rr,cc)),shape=(len(rows),nv)).tocsr()
    res=linprog(obj,A_ub=A,b_ub=np.array(bs),bounds=(-1,1),method='highs',options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9})
    out={'area':-res.fun if res.success else None,'success':res.success,'message':res.message,'variables':nv,'constraints':len(rows),'lower':[[str(a),str(b)] for a,b in lower],'upper':[[str(a),str(b)] for a,b in upper],'xs':list(map(str,xs)),'ts':list(map(str,ts))}
    if res.success:out['profiles']={k:res.x[offsets[k]:offsets[k]+len(grids[k])].tolist() for k in names}
    return out

if __name__=='__main__':
    half=F(1,2);h0=F(50,119)
    cases=[('baseline',[(F(0),half)],[(F(0),h0)])]
    for a in [F(1,200),F(1,100),F(1,50),F(1,25),F(3,50),F(1,10),F(3,20)]:
        for h in [F(2,5),h0,F(9,20),half]:cases.append((f'lower_start_{a}_h_{h}',[(a,half)],[(F(0),h)]))
    for u in [F(1,100),F(1,25),F(1,10),F(1,5)]:
        for h in [h0,F(9,20),half]:cases.append((f'upper_start_{u}_h_{h}',[(F(0),half)],[(u,h)]))
    for i in range(1,9):
        l=F(i,20)
        for gap in [F(1,100),F(1,40)]:
            if l+gap<half:cases.append((f'lower_gap_{l}_{gap}',[(F(0),l),(l+gap,half)],[(F(0),h0)]))
            if l+gap<h0:cases.append((f'upper_gap_{l}_{gap}',[(F(0),half)],[(F(0),l),(l+gap,h0)]))
    results=[];start=time.time()
    for name,lower,upper in cases:
        r=solve(lower,upper);r['case']=name;results.append(r)
        print(name,r['area'],r['variables'],r['constraints'],'seconds',round(time.time()-start,2),flush=True)
        with open('/tmp/erdos142-theta-root/domain-search-results.json','w') as f:json.dump(results,f,indent=2)
    print('BEST',max(results,key=lambda r:r['area'] or -1)['case'],max(r['area'] or 0 for r in results),'target',RHO,flush=True)
