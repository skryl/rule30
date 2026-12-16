from pathlib import Path
names=tuple('ForwardLoomBobbinRing'+s for s in 'Frame Card Check Facts Run Local Delivery Erase Result'.split())
Path('ring.manifest').write_text(''.join('Rule30/'+n+'.lean\n' for n in names))
L=[]
for n in names:
 ns=[]
 for row in open('Rule30/'+n+'.lean'):
  if row.startswith('namespace '):ns.append(row.strip().split(' ')[1])
  if row.startswith('end '):ns.pop()
  if row.startswith('theorem '):
   name=row.strip().split()[1]
   L.append('#print axioms '+'.'.join(ns)+'.'+name+'\n')
Path('Rule30/BobbinRingAudit.lean').write_text('import Rule30.'+names[-1]+'\n'+''.join(L))
