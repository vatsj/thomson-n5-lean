"""extract.decl(name) -> source text of one N=7 declaration (with its docstring), by name."""
import re,os
L=open(os.path.expanduser('~/repos/thomson-n7-lean/formal/lean/ThomsonN7/Solution.lean')).read().split('\n')
dre=re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*(?:lemma|theorem|def|abbrev|structure|instance|inductive)\s+([^\s:({\[]+)')
starts=[(i,dre.match(l).group(1)) for i,l in enumerate(L) if dre.match(l)]
def decl(name,after=0):
    for k,(i,n) in enumerate(starts):
        if n==name and i>=after:
            a=i
            if L[a-1].rstrip().endswith('-/'):
                j=a-1
                while not L[j].lstrip().startswith('/--'): j-=1
                a=j
            b=starts[k+1][0] if k+1<len(starts) else len(L)
            # stop at docstring of the next decl / section commands / blank tail
            seg=L[a:b]
            for q in range(i-a+1,len(seg)):
                if re.match(r'^(/--|/-!|end |namespace |section |open |variable|/- )',seg[q]): seg=seg[:q]; break
            while seg and not seg[-1].strip(): seg.pop()
            return '\n'.join(seg)
    raise KeyError(name)
def n5(t):
    return (t.replace('pentBipyramid','triBipyramid').replace('Fin 7','Fin 5').replace('SphereConfig 7','SphereConfig 5')
             .replace('pent_norm','tri_norm').replace('ThomsonN7','ThomsonN5').replace('pentagonal','triangular'))
