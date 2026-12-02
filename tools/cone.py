"""Approximate dependency cone of the N=7 final theorems, by token matching (over-approximation: a declaration is
kept if its last name component appears as a token in a kept declaration). Prints per-block kept/total counts and
writes tools/cone_unused.txt (declarations certainly NOT needed)."""
import re,os,collections
L=open(os.path.expanduser('~/repos/thomson-n7-lean/formal/lean/ThomsonN7/Solution.lean')).read().split('\n')
dre=re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*(lemma|theorem|def|abbrev|structure|instance|inductive)\s+([^\s:({\[]+)')
decl=[]
for i,l in enumerate(L):
    m=dre.match(l)
    if m: decl.append([i,m.group(2)])
for k in range(len(decl)): decl[k].append(decl[k+1][0] if k+1<len(decl) else len(L))
tok=re.compile(r"[A-Za-z_ψφΨΦλΛαβγδτεη][A-Za-z0-9_'.ψφΨΦλΛαβγδτεη₀-₉]*")
short=collections.defaultdict(list)
for k,(a,n,b) in enumerate(decl): short[n.split('.')[-1]].append(k)
toks=[]
for a,n,b in decl:
    s=set()
    for t in tok.findall('\n'.join(L[a:b])):
        for part in t.split('.'): s.add(part)
    toks.append(s)
keep=set(k for k,(a,n,b) in enumerate(decl) if n in('thomson_seven','thomson_seven_unique')); stack=list(keep)
while stack:
    k=stack.pop()
    for t in toks[k]:
        for j in short.get(t,()):
            if j<=k and j not in keep: keep.add(j); stack.append(j)   # only earlier declarations can be used
bs=[i for i,l in enumerate(L) if re.match(r'/- BEGIN ',l) or re.match(r'^section (Asm_|RegLocal)',l)]; bs=[0]+bs+[len(L)]
for a,b in zip(bs,bs[1:]):
    ks=[k for k,(x,n,y) in enumerate(decl) if a<=x<b]
    if ks: print(f"{a+1:6d}-{b:6d} kept {sum(k in keep for k in ks):4d}/{len(ks):4d}  {L[a][:50]}")
open('tools/cone_unused.txt','w').write('\n'.join(f"{a+1}\t{n}" for k,(a,n,b) in enumerate(decl) if k not in keep))
print(len(keep),len(decl))
