"""Copy a line range of the frozen N=7 Solution.lean into an N=5 module (namespace renamed), for blocks that are
generic in N. usage: split.py <Module> <first> <last> <imports,comma-sep> [inner]   ('inner' = range lies inside
`namespace ThomsonN7` (lines 18-6598), so wrap it)."""
import sys,os
src=os.path.expanduser('~/repos/thomson-n7-lean/formal/lean/ThomsonN7/Solution.lean')
L=open(src).read().split('\n'); name,a,b,imps=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),sys.argv[4].split(',')
inner=len(sys.argv)>5
body='\n'.join(L[a-1:b]).replace('ThomsonN7','ThomsonN5')
head=''.join(f'import ThomsonN5.{i}\n' for i in imps)+f'\n/-! Ported verbatim from the N = 7 package (Solution.lean lines {a}-{b}); generic in N. -/\n\nopen Real\n\n'
if inner: body='namespace ThomsonN5\n\n'+body+'\n\nend ThomsonN5'
open(f'ThomsonN5/{name}.lean','w').write(head+body+'\n')
