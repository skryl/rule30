from pathlib import Path
import re
with open('lyric-audit.lean','w') as out:
 print('import Rule30.TrackLyricResult',file=out)
 for f in sorted(Path('Rule30').glob('TrackLyric*.lean')):
  ns=''
  for t in f.read_text().splitlines():
   if t.startswith('namespace '):ns=(ns+'.'+t.split()[1]).lstrip('.')
   if t.startswith('end '):ns='' if ns==t.split()[1] else ns.removesuffix('.'+t.split()[1])
   if ns and (m:=re.match(r'^(?:theorem|def|inductive|structure|abbrev) ([A-Za-z0-9_.]+)',t)):print(f'#print axioms {ns}.{m.group(1)}',file=out)
