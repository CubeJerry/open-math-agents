from pathlib import Path
from fractions import Fraction as F
import json,shutil,hashlib,os,subprocess,re,time
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle
out=Path(__file__).resolve().parent
S=json.loads((out/'certificates/lp-source-certificate.json').read_text());A=json.loads((out/'certificates/amplified-lp-source-certificate.json').read_text())
p,q,w=map(F,A['outer_parameters']);U=F(1);P=2*w+q-1;V=1-w-q/2;M=p-1
E=[(w/2,w/2+q/4),(-p/4,F(0))];old=[((1-V)/4,(1+P)/4),((-1-M)/4,(U-1)/4)]
rects=[tuple(map(F,z))for z in S['rectangles']]
fig,axs=plt.subplots(1,2,figsize=(9.5,5.8),constrained_layout=False)
fig.subplots_adjust(left=.08,right=.98,top=.79,bottom=.23,wspace=.23)
fig.suptitle('A coupled angular section exceeds the product area',fontsize=15,fontweight='bold',x=.52,y=.965)
fig.text(.52,.89,'Cross-section at outer upper-height offset 0',ha='center',fontsize=10,color='#475569')
for ax in axs:
 for a,b in E:
  for c,d in E:ax.add_patch(Rectangle((float(a),float(c)),float(b-a),float(d-c),facecolor='#e8edf1',edgecolor='#cbd5e1',lw=.7))
 ax.set_xlim(-.335,.305);ax.set_ylim(-.335,.305);ax.set_aspect('equal');ax.set_xticks([-.25,0,.25]);ax.set_yticks([-.25,0,.25]);ax.set_xlabel('Angular coordinate 1');ax.set_ylabel('Angular coordinate 2');ax.tick_params(labelsize=9)
 ax.spines[['top','right']].set_visible(False)
for a,b in old:
 for c,d in old:axs[0].add_patch(Rectangle((float(a),float(c)),float(b-a),float(d-c),facecolor='#4263a9',edgecolor='none'))
for a,b,c,d in rects:
 for e,f in E:
  for g,h in E:
   l,r=max(a,e),min(b,f);bot,top=max(c,g),min(d,h)
   if l<r and bot<top:axs[1].add_patch(Rectangle((float(l),float(bot)),float(r-l),float(top-bot),facecolor='#00877c',edgecolor='none'))
oldarea=sum(b-a for a,b in old)**2
axs[0].set_title(f'Previous product section\nArea {float(oldarea):.9f}',fontsize=11,pad=10)
axs[1].set_title(f'Certified joint section\nArea {float(F(S["area_in_E0_square"])):.9f}',fontsize=11,pad=10)
fig.text(.52,.035,'Grey: common allowed envelope. Filled: selected angular support.\nThe final lower bound pairs coordinates across 17 favorable height classes.',ha='center',fontsize=9,color='#475569')
fig.savefig(out/'joint-angular-fibers.png',dpi=180);fig.savefig(out/'joint-angular-fibers.svg');plt.close(fig)
fig,ax=plt.subplots(figsize=(7.8,3.9));bins=A['bins'];xs=[float(F(z['lower']))for z in bins];heights=[float(F(z['sqrt_lower_bound'])-F(z['mean_old_capacity']))for z in bins]
ax.bar(xs,heights,width=float(F(1,4000)),align='edge',color='#00877c',edgecolor='white',lw=.5)
ax.set_xlabel('Outer upper-height offset');ax.set_ylabel('Gain in effective angular base');ax.set_title('The 17 positive height-class gains',loc='left',fontweight='bold');ax.spines[['top','right']].set_visible(False);ax.ticklabel_format(axis='x',style='plain');fig.tight_layout();fig.savefig(out/'height-class-gains.svg');plt.close(fig)
