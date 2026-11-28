#!/usr/bin/env python3
"""Verify the fixed geometric and amplification data using rational arithmetic only.

This program has no optimizer, floating-point dependency, Lean dependency, or
input depending on the unknown extremal function. The mathematical passage
from these inequalities to the lower bound is in RESULT.md.
"""
from pathlib import Path
from fractions import Fraction as F
import json,hashlib,itertools
ROOT=Path(__file__).resolve().parent
sp=ROOT/'certificates/lp-source-certificate.json';ap=ROOT/'certificates/amplified-lp-source-certificate.json'
S=json.loads(sp.read_text());A=json.loads(ap.read_text())
assert hashlib.sha256(sp.read_bytes()).hexdigest()==A['source_sha256']
low=[tuple(map(F,x))for x in S['lower']];up=[tuple(map(F,x))for x in S['upper']]
T={k:list(map(F,v))for k,v in S['profiles'].items()}
assert len(T['L'])==len(T['W'])==len(low)
assert all(len(T[k])==len(up)for k in['P','U','V','M'])
assert all(-1<=v<=1 for vs in T.values()for v in vs)
assert all(0<a<b<F(1,2)for a,b in low)
assert all(0<a<b<F(1,4)for a,b in up)
for i in range(len(low)):assert 0<=T['L'][i]+T['W'][i]<=1
for k in range(len(up)):
 P,U,V,M=[T[x][k]for x in['P','U','V','M']]
 assert P+V>=0 and U+M>=0 and P+U+2*V<=2 and P+U+2*M<=2
height_cells=sorted(low+[(a+F(1,2),b+F(1,2))for a,b in up])
gap=min(c-b for (a,b),(c,d)in zip(height_cells,height_cells[1:]))
assert gap==F(S['source_gap'])>0
incidences=0;angular_checks=0
for i,(a,b)in enumerate(low):
 for j in range(i,len(low)):
  c,d=low[j]
  for k,(u,v)in enumerate(up):
   if (a+c)/2<=v and(b+d)/2>=u:
    incidences+=1
    for z in['P','U']:assert T['L'][i]+T['L'][j]+T[z][k]<=1
    for z in['V','M']:assert T['W'][i]+T['W'][j]+T[z][k]<=1
    lo=-(T['L'][i]+T['L'][j])/2;hi=(T['W'][i]+T['W'][j])/2
    doubled=[((1-T['V'][k])/2,(1+T['P'][k])/2),((-1-T['M'][k])/2,(-1+T['U'][k])/2)]
    for l,h in doubled:
     assert all(min(hi,h+n)<=max(lo,l+n)for n in range(-2,3))
     angular_checks+=1
assert incidences==S['ll_incidence_count']==1617
translation=F(S['source_height_translation']);rects=[]
for i,(a,b)in enumerate(low):rects.append((a-translation,b-translation,-T['L'][i]/2,T['W'][i]/2))
for i,(a,b)in enumerate(up):
 P,U,V,M=[T[x][i]for x in['P','U','V','M']]
 rects.extend([(a+F(1,2)-translation,b+F(1,2)-translation,(1-V)/4,(1+P)/4),(a+F(1,2)-translation,b+F(1,2)-translation,(-1-M)/4,(-1+U)/4)])
assert rects==[tuple(map(F,x))for x in S['rectangles']]
assert len(rects)==239
assert all(-F(1,2)<=a<b<=F(1,2)and-F(1,2)<=c<d<=F(1,2)for a,b,c,d in rects)
for X,Y in itertools.combinations(rects,2):
 assert min(X[1],Y[1])<=max(X[0],Y[0])or min(X[3],Y[3])<=max(X[2],Y[2])
p,q,w=map(F,A['outer_parameters']);r=p+q;h=(1-w)/r
assert 0<p<2 and 0<q<2 and 0<w<1 and 0<h<F(1,2)
def widths(t):
 U=1-2*p*t;P0=2*w+q-1+2*q*t;P=min(U,P0)
 V=min(1-2*w-2*q*t,1-w-q/2+(p-q)*t);M=min(V,p-1+2*p*t)
 return P,U,V,M
def capacity(t):return sum(widths(t))/4
def lower_width(s):return(p*s+min(w+q*s,1-p*s))/2
lower_cuts=[F(0),h,F(1,2)]
upper_cuts=sorted({F(0),h,(2-p-w-q/2)/r,(q/2-w)/r,(1-w-q/2)/r})
assert all(0<=t<=h for t in upper_cuts)
base=sum((b-a)*(lower_width(a)+lower_width(b))/2 for a,b in zip(lower_cuts,lower_cuts[1:]))+sum((b-a)*(capacity(a)+capacity(b))/2 for a,b in zip(upper_cuts,upper_cuts[1:]))
assert base==F(A['base_outer_area'])==F(206427919027,678822400000)
c0=(p+q/2+w)/4
assert capacity(0)==c0

def common_envelope(a,b):return[(w/2+q*b/2,w/2+q/4+q*a/2),(-p/4-p*a/2,-p*b/2)]
def overlap(a,b,arcs):return sum(max(F(0),min(b,d)-max(a,c))for c,d in arcs)
def area(arcs,dx=F(0),dy=F(0)):return sum(overlap(a+dx,b+dx,arcs)*overlap(c+dy,d+dy,arcs)for a,b,c,d in rects)
assert area(common_envelope(0,0))==F(S['area_in_E0_square'])
gain=F(0);prefactor=F(1);last=F(0)
for bin in A['bins']:
 a,b=F(bin['lower']),F(bin['upper']);assert last<=a<b;last=b
 assert b-a==F(1,4000)
 # All selected bins stay before every relevant affine switching point.
 assert b<min(t for t in upper_cuts if t>0)
 E=common_envelope(a,b);J=area(E,F(bin['shift_x']),F(bin['shift_y']))
 assert J==F(bin['joint_area'])
 z=F(bin['sqrt_lower_bound']);assert 0<z and z*z<J
 assert J-z*z==F(bin['sqrt_margin'])
 mean=(capacity(a)+capacity(b))/2
 assert mean==c0+r*(a+b)/8==F(bin['mean_old_capacity'])
 single=capacity(a)-p*(b-a)/2
 assert single==F(bin['common_single_capacity'])>0
 contribution=(b-a)*(z-mean)
 assert contribution==F(bin['base_gain'])>0
 gain+=contribution;prefactor*=single/z
assert len(A['bins'])==17
assert gain==F(A['rational_base_gain'])==F(231590243,16000000000000)
B=base+gain;target=F(A['clean_rho_target'])
assert B==F(A['rational_effective_base'])==F(258047180709107019,848528000000000000)
assert prefactor==F(A['prefactor'])
assert target==F(6082231,20000000)and B>target
assert B-target==F(A['margin_to_clean_target'])
assert 0<17-28*target and(17-28*target)**2<72
# One deliberately large, explicit finite dimension, with conservative outer loss.
mesh=10**12;safe=B-F(100,mesh);q_integer=30411156;d=17*q_integer
assert safe>target+F(1,10**8)
assert F(1)+q_integer*F(1,10**8)/target>2
assert d%2==0
report={'status':'passed','arithmetic':'Python Fraction only','source_sha256':hashlib.sha256(sp.read_bytes()).hexdigest(),'amplification_sha256':hashlib.sha256(ap.read_bytes()).hexdigest(),'source_height_cells':len(height_cells),'source_rectangles':len(rects),'source_minimum_gap':str(gap),'ll_height_incidences':incidences,'direct_ll_angular_checks':angular_checks,'verified_bins':len(A['bins']),'base_area':str(base),'base_gain':str(gain),'effective_base':str(B),'clean_target':str(target),'target_comparison_squared_margin':str(F(72)-(17-28*target)**2),'finite_outer_mesh':mesh,'conservative_effective_base_loss':str(F(100,mesh)),'explicit_outer_dimension':d,'explicit_torus_dimension':2*d,'scope':'Exact finite geometric/arithmetic hypotheses; see RESULT.md for potential, pairing, and integer-transfer proofs.'}
(ROOT/'certificates/verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
