"""Exact integration of a finite portfolio of joint angular fibers.

For each height cell pair choose either the original product, one fixed
translated source, or its coordinate transpose. All selections are exact.
"""
from exact_product_fiber import *
import json
import argparse


def main(n=40,den=2000):
    op,oq,ow=F(122951,100000),F(89181,100000),F(10819,100000)
    step=F(1,den);R=op+oq
    assert n*step<(2-op-ow-oq/2)/R
    S=full_signed(F(3,8),F(3,2),F(49,64));tr=(F(39,128),F(7,32))
    base=sum(map(area,full_signed(op,oq,ow)))
    common=[];mean=[]
    for i in range(n):
        l=i*step;r=(i+1)*step
        common.append([(ow/2+oq*r/2,ow/2+oq/4+oq*l/2),(-op/4-op*l/2,-op*r/2)])
        mean.append(section_capacity((l+r)/2,op,oq,ow))
    gain=F(0);cells=[];best=F(0)
    for i in range(n):
        for j in range(i,n):
            a,_=fiber_area(S,tr,common[i],common[j])
            b=a if i==j else fiber_area(S,tr,common[j],common[i])[0]
            val=max(a,b);increment=val-mean[i]*mean[j]
            if increment>0:
                multiplicity=1 if i==j else 2
                gain+=multiplicity*step**2*increment
                cells.append({'i':i,'j':j,'multiplicity':multiplicity,'transpose':b>a,'area':str(val),'gain_density':str(increment)})
                best=max(best,increment)
        if i%10==0:print('row',i,'gain',float(gain),'positive_pairs',len(cells),flush=True)
    volume=base**2+gain
    out={'outer_parameters':[str(v)for v in[op,oq,ow]],'source_parameters':['3/8','3/2','49/64'],
         'translation':['39/128','7/32'],'step':str(step),'count':n,'exact_gain':str(gain),
         'gain_decimal':float(gain),'ideal_volume':str(volume),'ideal_volume_decimal':float(volume),
         'effective_two_dimensional_density':float(volume)**.5,'largest_fiber_gain':str(best),'positive_cells':cells}
    target=Path(__file__).with_name(f'integrated-joint-fibers-{n}-{den}.json')
    target.write_text(json.dumps(out,indent=2)+'\n')
    print({k:v for k,v in out.items()if k!='positive_cells'})


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--count',type=int,default=40);p.add_argument('--denominator',type=int,default=2000);a=p.parse_args()
    main(a.count,a.denominator)
