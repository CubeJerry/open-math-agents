from pathlib import Path
from fractions import Fraction as F
import json,hashlib,sys

if len(sys.argv)<2: raise SystemExit('usage: audit_lp_source.py CERTIFICATE_JSON [REPORT_JSON]')
path=Path(sys.argv[1])
raw=path.read_bytes();d=json.loads(raw)
low=[tuple(map(F,z))for z in d['lower']]
up=[tuple(map(F,z))for z in d['upper']]
ps={k:list(map(F,v))for k,v in d['profiles'].items()}
assert all(len(ps[k])==len(low)for k in ['L','W'])
assert all(len(ps[k])==len(up)for k in ['P','U','V','M'])
assert all(F(0)<a<b<F(1,2)for a,b in low)
assert all(F(0)<a<b<F(1,2)for a,b in up)
assert all(-1<=v<=1 for vs in ps.values()for v in vs)
for i in range(len(low)):assert 0<=ps['L'][i]+ps['W'][i]<=1
for j in range(len(up)):
 P,U,V,M=[ps[k][j]for k in ['P','U','V','M']]
 assert 0<=P+V and 0<=M+U
 assert P+U+2*V<=2 and P+U+2*M<=2
heights=sorted(low+[(a+F(1,2),b+F(1,2))for a,b in up])
gaps=[c-b for (a,b),(c,e)in zip(heights,heights[1:])]
assert min(gaps)>0 and min(gaps)==F(d['source_gap'])
# Independently exclude every possible positive-carry category other than LL->U.
assert max(b for a,b in heights)<F(3,4)
assert min(a for a,b in low)>0
assert min(a+F(1,2)for a,b in up)>F(1,2)
# Direct interval arithmetic for each LL->U angular branch, rather than relying
# solely on the LP inequality labels.
closed_incidence=strict_incidence=angular_checks=0
min_constraint_slack=F(10)
def no_integer_open(lo,hi):
 first=lo.numerator//lo.denominator+1
 return not first<hi
for i,(a,b) in enumerate(low):
 for j in range(i,len(low)):
  c,e=low[j]
  lo,hi=(a+c)/2,(b+e)/2
  for k,(u,v)in enumerate(up):
   if lo<=v and hi>=u:
    closed_incidence+=1
    for name in ['P','U']:
     slack=1-ps['L'][i]-ps['L'][j]-ps[name][k]
     assert slack>=0
     min_constraint_slack=min(min_constraint_slack,slack)
    for name in ['V','M']:
     slack=1-ps['W'][i]-ps['W'][j]-ps[name][k]
     assert slack>=0
     min_constraint_slack=min(min_constraint_slack,slack)
   if lo<v and hi>u:
    strict_incidence+=1
    ax,bx=-ps['L'][i]/2,ps['W'][i]/2
    az,bz=-ps['L'][j]/2,ps['W'][j]/2
    if ax>=bx or az>=bz:continue
    for ay,by in [((1-ps['V'][k])/4,(1+ps['P'][k])/4),((-1-ps['M'][k])/4,(-1+ps['U'][k])/4)]:
     if ay>=by:continue
     angular_checks+=1
     assert no_integer_open(ax+az-2*by,bx+bz-2*ay),(i,j,k,ax+az-2*by,bx+bz-2*ay)
assert closed_incidence==d['ll_incidence_count']
tau1=F(d['source_height_translation']);tau2=F(d['source_angular_translation'])
assert tau2==0
P0,Q0,W0=F(122951,100000),F(89181,100000),F(10819,100000)
assert tau1==P0/4
rects=[]
for i,(a,b)in enumerate(low):rects.append((a-tau1,b-tau1,-ps['L'][i]/2,ps['W'][i]/2))
for i,(a,b)in enumerate(up):
 P,U,V,M=[ps[k][i]for k in ['P','U','V','M']]
 rects += [(a+F(1,2)-tau1,b+F(1,2)-tau1,(1-V)/4,(1+P)/4),(a+F(1,2)-tau1,b+F(1,2)-tau1,(-1-M)/4,(-1+U)/4)]
assert rects==[tuple(map(F,z))for z in d['rectangles']]
assert all(-F(1,2)<=a<b<=F(1,2) and -F(1,2)<=u<=v<=F(1,2)for a,b,u,v in rects)
nonempty=[r for r in rects if r[0]<r[1]and r[2]<r[3]]
for i,(a,b,u,v)in enumerate(nonempty):
 for c,e,w,z in nonempty[i+1:]:
  assert max(a,c)>=min(b,e) or max(u,w)>=min(v,z)
E=[(W0/2,(2*W0+Q0)/4),(-P0/4,F(0))]
assert E[1][1]<E[0][0]
area=sum(max(F(0),min(b,e)-max(a,c))*max(F(0),min(v,z)-max(u,w)) for a,b,u,v in rects for c,e in E for w,z in E)
assert area==F(d['area_in_E0_square'])
report={'input':str(path),'input_sha256':hashlib.sha256(raw).hexdigest(),'status':'PASS exact independent arithmetic and omitted-case audit','lower_intervals':len(low),'upper_intervals':len(up),'rectangles':len(rects),'closed_ll_incidence_count':closed_incidence,'strict_ll_incidence_count':strict_incidence,'direct_angular_branch_checks':angular_checks,'minimum_ll_constraint_slack':str(min_constraint_slack),'minimum_height_gap':str(min(gaps)),'max_source_height':str(max(b for a,b in heights)),'source_potential_coefficient_sufficient':str(2+6/min(gaps)**2),'area_in_E0_square':str(area),'area_decimal':float(area),'notes':['All interval endpoints are treated as open; closed overlap checks are conservative.','Positive height carry can only be LL->U; LH needs midpoint above 3/4, HH above 1, and carries >=2 are excluded by heights in (0,1).','Local lower and upper signed angular inequalities match the checked lower_width_jensen and upper_width_jensen hypotheses.','Translation preserves AP relations; the translated source is intersected with outer envelopes, and restriction preserves its potential inequality.','All translated rectangles have disjoint interiors and lie in the canonical square, so the exact clipped rectangle sum has no multiplicity.','Nonuniform source intervals and missing support cause no additional case: equal endpoint interval gives same midpoint interval under zero carry; different intervals are separated by the positive minimum gap.','This audit does not establish outer-envelope no-upward properties, integrated outer-cell volume, or a fully formal four-dimensional Roth transfer.']}
if len(sys.argv)>2: Path(sys.argv[2]).write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
