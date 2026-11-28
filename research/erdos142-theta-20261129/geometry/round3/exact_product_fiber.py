"""Exact polygon intersections for joint angular fibers in dimension four."""
from general_signed_family import *

def envelope_arcs(t,p,q,w):
    U=1-2*p*t;P=min(U,2*w+q-1+2*q*t)
    V1=1-2*w-2*q*t;M0=p-1+2*p*t;Me=min(V1,M0)
    return [((1-V1)/4,(1+P)/4),((-1-Me)/4,(-1+U)/4)]

def section_capacity(t,p,q,w):
    U=1-2*p*t;P0=2*w+q-1+2*q*t;P=min(U,P0)
    V=min(1-2*w-2*q*t,(2-U-P0)/2);M=min(V,p-1+2*p*t)
    return (P+U+V+M)/4

def rectangle(x0,x1,y0,y1):
    return [(x0,y0),(x1,y0),(x1,y1),(x0,y1)]

def fiber_area(source,translation,arcs_x,arcs_y,matrix=(1,0,0,1)):
    a,b,c,d=matrix
    transformed=[[(a*x+b*y-translation[0],c*x+d*y-translation[1])for x,y in P]for P in source]
    rects=[rectangle(x0,x1,y0,y1)for x0,x1 in arcs_x for y0,y1 in arcs_y if x0<x1 and y0<y1]
    pieces=[]
    for P in transformed:
        if not P:continue
        xmin=min(x for x,y in P);xmax=max(x for x,y in P)
        ymin=min(y for x,y in P);ymax=max(y for x,y in P)
        irange=range(math.ceil(-F(1,2)-xmax),math.floor(F(1,2)-xmin)+1)
        jrange=range(math.ceil(-F(1,2)-ymax),math.floor(F(1,2)-ymin)+1)
        for i,j in product(irange,jrange):
            Q=shift(P,i,j)
            for R in rects:
                if xmax+i<=R[0][0] or xmin+i>=R[1][0] or ymax+j<=R[0][1] or ymin+j>=R[2][1]:continue
                common=intersection(Q,R)
                if area(common)>0:pieces.append(common)
    return sum(map(area,pieces)),pieces

if __name__=='__main__':
    import json
    op,oq,ow=F(69,56),F(25,28),F(3,28)
    sp,sq,sw=F(3,8),F(3,2),F(49,64)
    S=full_signed(sp,sq,sw);trans=(F(39,128),F(7,32))
    E=envelope_arcs(F(0),op,oq,ow)
    val,pieces=fiber_area(S,trans,E,E)
    old=section_capacity(F(0),op,oq,ow)**2
    out={'source_parameters':[str(v)for v in [sp,sq,sw]],'translation':[str(v)for v in trans],
         'outer_parameters':[str(v)for v in [op,oq,ow]],'fiber_area':str(val),'fiber_area_decimal':float(val),
         'old_product_capacity':str(old),'old_product_capacity_decimal':float(old),
         'gain':str(val-old),'gain_decimal':float(val-old),
         'pieces':[[[str(x),str(y)]for x,y in P]for P in pieces]}
    print(json.dumps(out,indent=2))
    Path(__file__).with_name('exact-product-fiber.json').write_text(json.dumps(out,indent=2)+'\n')
