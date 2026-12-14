from pathlib import Path
import re
MODS='DualCore DualHand DualWords DualPack DualCheck DualBlock DualTransition DualStream DualPeriod DualOrbit DualClock DualWrites DualPatch DualTouch DualStock DualEncoding DualCycle DualLiteral DualPorts Dual'.split()
assert {p.stem for p in Path('ready15/Rule30').glob('*.lean')}==set(MODS)
with open('audit15.lean','w')as out:
 print('import Rule30.Dual',file=out)
 for m in MODS:
  ns=[]
  for line in Path('ready15/Rule30/'+m+'.lean').read_text().splitlines():
   if line.startswith('namespace '): ns.append(line.split()[1])
   if line.startswith('end '):ns.pop()
   if line.startswith('theorem '):print('#print axioms '+'.'.join(ns+[line.split()[1]]),file=out)
v=Path('verify14').read_text().replace('14','15')
v=re.sub(r'./lean15 .+',r'./lean15 '+' '.join(MODS),v)
v=v.replace('PYTHONPATH=.:../ready12:../ready13','PYTHONPATH=.:../ready12:../ready13:../ready14')
Path('verify15').write_text(v)
Path('verify15').chmod(0o755)
