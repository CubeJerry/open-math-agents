"""Exact scalar certificate for rare-height pairing amplification."""
from fractions import Fraction as F
from pathlib import Path
import json


def main():
    A=F(206427919027,678822400000)
    J=F(120829218185171,600000000000000)
    delta=F(1,400);cbar=F(35725133,80000000)
    c0=F(356721,800000);p=F(122951,100000)
    single=c0-p*delta/2
    n=10**12;d=20000;beta=F(3041,10000)
    base_lower=F(304102,10**6);buffered=F(304102001,10**9)
    root=cbar+(buffered-A)/delta
    assert root>0 and J>root**2
    assert buffered-F(100,n)>base_lower
    assert J<F(1,4) and single>F(2,5)
    assert J-F(10,n)>max(F(1,5),single**2)
    bernoulli=F(9,10)*(1+d*(base_lower-beta)/beta)
    assert bernoulli==F(30969,30410)>1
    old_comparison=(17-28*beta)/6
    assert old_comparison>0 and old_comparison**2<2
    out={'outer_area':str(A),'joint_area':str(J),'height_length':str(delta),
         'old_mean_section':str(cbar),'common_single_area':str(single),
         'effective_base_buffered_lower_bound':str(buffered),
         'root_squared_margin':str(J-root**2),'finite_mesh':n,
         'finite_base_lower_bound':str(base_lower),'outer_dimension':d,
         'total_dimension':2*d,'effective_density_target':str(beta),
         'volume_lower_bound_description':f'volume > ({beta})^{d}',
         'bernoulli_multiplier':str(bernoulli),
         'old_density_comparison_margin':str(2-old_comparison**2),
         'status':'Exact scalar checks plus ordinary proof; no full Lean claim.'}
    Path(__file__).with_name('pairing-amplification-certificate.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out,indent=2))


if __name__=='__main__':main()
