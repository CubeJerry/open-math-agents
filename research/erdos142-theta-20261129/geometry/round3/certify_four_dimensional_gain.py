"""Exact rational area certificate for a nonproduct four-dimensional block.

Potential existence and finite inner approximation are proved separately in
joint-fiber-construction.md. No floating-point optimization enters this file.
"""
from exact_product_fiber import *
import json

op,oq,ow=F(122951,100000),F(89181,100000),F(10819,100000)
sp,sq,sw=F(3,8),F(3,2),F(49,64)
delta=F(1,400);translation=(F(39,128),F(7,32))
outer=full_signed(op,oq,ow);source=full_signed(sp,sq,sw)
assert sum(map(area,source))==F(329,1280)
base=sum(map(area,outer));assert base==F(206427919027,678822400000)
R=op+oq
cuts=[(2-op-ow-oq/2)/R,(oq/2-ow)/R,(1-oq/2-ow)/R]
assert 0<delta<min(cuts)
common=[(ow/2+oq*delta/2,ow/2+oq/4),(-op/4,-op*delta/2)]
for t in [F(0),delta]:
    E=envelope_arcs(t,op,oq,ow)
    assert all(a0<=b0<b1<=a1 for (a0,a1),(b0,b1)in zip(E,common))
fiber,pieces=fiber_area(source,translation,common,common)
c0=section_capacity(F(0),op,oq,ow)
assert c0==F(356721,800000)
assert section_capacity(delta,op,oq,ow)==c0+R*delta/4
mean=c0+R*delta/8
gain=delta**2*(fiber-mean**2)
assert gain==F(7535919664481,614400000000000000000)
volume=base**2+gain
target=F(1849501,20000000)
assert volume-target>F(4,10**9)
# rho_*^2=(361-204*sqrt(2))/784. This rational squaring test is exact.
threshold=(361-784*target)/204
assert 0<threshold and threshold**2<2
out={'outer_parameters':[str(x)for x in[op,oq,ow]],
     'source_parameters':[str(x)for x in[sp,sq,sw]],
     'translation':[str(x)for x in translation],
     'height_rectangle_side':str(delta),'common_envelope':[[str(a),str(b)]for a,b in common],
     'base_area':str(base),'source_area':str(sum(map(area,source))),
     'joint_fiber_area':str(fiber),'mean_old_one_dimensional_capacity':str(mean),
     'four_dimensional_gain':str(gain),'four_dimensional_gain_decimal':float(gain),
     'ideal_four_dimensional_volume':str(volume),'ideal_four_dimensional_volume_decimal':float(volume),
     'strict_achievable_target':str(target),'margin_above_target':str(volume-target),
     'sqrt2_comparison_threshold':str(threshold),'positive_squared_comparison_margin':str(2-threshold**2),
     'intersection_pieces':[[[str(x),str(y)]for x,y in P]for P in pieces]}
Path(__file__).with_name('four-dimensional-gain-certificate.json').write_text(json.dumps(out,indent=2)+'\n')
for k,v in out.items():
    if k!='intersection_pieces':print(k,v)
