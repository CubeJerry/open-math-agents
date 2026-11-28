from joint_fiber_heights import *
from pathlib import Path
from math import floor

def certify(n=192):
    raw=run(n=n,t1=F(0),t2=F(0));assert raw['success']
    eps=F(1,10**10)
    ps={k:[F(floor(v*10**9),10**9)-eps for v in vs]for k,vs in raw['profiles'].items()}
    low=[tuple(map(F,z))for z in raw['lower']];up=[tuple(map(F,z))for z in raw['upper']]
    for k,vs in ps.items():assert all(-1<=v<=1 for v in vs),k
    for i in range(len(low)):assert 0<=ps['L'][i]+ps['W'][i]<=1
    for i in range(len(up)):
        P,U,V,M=[ps[k][i]for k in ['P','U','V','M']]
        assert P+U+2*V<=2 and P+U+2*M<=2 and P+V>=0 and U+M>=0
    pairs=0
    for i,(a,b)in enumerate(low):
        for j,(c,d)in enumerate(low):
            if j<i:continue
            for k,(u,v)in enumerate(up):
                if (a+c)/2<=v and(b+d)/2>=u:
                    for x in ['P','U']:assert ps['L'][i]+ps['L'][j]+ps[x][k]<=1
                    for x in ['V','M']:assert ps['W'][i]+ps['W'][j]+ps[x][k]<=1
                    pairs+=1
    assert max(b for a,b in up)<F(1,4)
    intervals=sorted(low+[(a+F(1,2),b+F(1,2))for a,b in up])
    gap=min(c-b for (a,b),(c,d)in zip(intervals,intervals[1:]));assert gap>0
    t1=P0/4;rects=[]
    for i,(a,b)in enumerate(low):rects.append((a-t1,b-t1,-ps['L'][i]/2,ps['W'][i]/2))
    for i,(a,b)in enumerate(up):
        P,U,V,M=[ps[k][i]for k in ['P','U','V','M']]
        rects.extend([(a+F(1,2)-t1,b+F(1,2)-t1,(1-V)/4,(1+P)/4),(a+F(1,2)-t1,b+F(1,2)-t1,(-1-M)/4,(-1+U)/4)])
    def measure(rects,J1,J2):
        return sum(max(F(0),min(b,d)-max(a,c))*max(F(0),min(v,z)-max(u,w))for a,b,u,v in rects for c,d in J1 for w,z in J2)
    area=measure(rects,envelope(F(0)),envelope(F(0)))
    out={'status':'exact geometry constraints verified','n':n,'raw_float_area':raw['area'],'area_in_E0_square':str(area),'area_decimal':float(area),'lower':raw['lower'],'upper':raw['upper'],'profiles':{k:list(map(str,vs))for k,vs in ps.items()},'source_gap':str(gap),'ll_incidence_count':pairs,'source_height_translation':str(t1),'source_angular_translation':'0','rectangles':[[str(z)for z in r]for r in rects]}
    path=Path('/tmp/erdos142-theta-root/lp-source-certificate.json');path.write_text(json.dumps(out,indent=2)+'\n');print('CERTIFIED',float(area),'rectangles',len(rects),'LL incidences',pairs,'gap',gap,flush=True)
    return out
if __name__=='__main__':certify()
