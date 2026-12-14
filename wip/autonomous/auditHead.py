import re
with open('AuditHead.lean','w') as out:
 print('import Rule30.WatchHeadPersistent\nimport Rule30.WatchHeadRun',file=out)
 for m in open('modulesHead').read().split():
  ns=[]
  for l in open(m+'.lean'):
   if l.startswith('namespace '):ns.append(l.split()[1])
   if l.startswith('end '):ns.pop()
   if l.startswith('theorem '):print('#print axioms','.'.join(ns)+'.'+l.split()[1],file=out)
