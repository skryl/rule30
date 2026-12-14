from pathlib import Path
def load(file='tf8'):
 W=[None]*32768
 for l in Path(file).read_text().splitlines():
  if not l[0].isdigit():continue
  t,a,b,w,n=l.split();k=int(a)|(int(b)<<7)|(int(t)<<14)
  assert W[k] is None
  W[k]=int(w,16)
 assert all(x is not None and x<2**48 for x in W)
 return W
def planes(W):
 N=len(W);a=bytearray(48*N//8)
 for i,w in enumerate(W):
  for j in range(48):
   if (w>>j)&1:a[(j*N+i)//8]|=1<<(i%8)
 return int.from_bytes(a,'little')
def write(table):
 path=Path('Rule30/CompassFourTable.lean')
 chunks=[]
 for j in range(48):
  p=(table>>(j*32768))&((1<<32768)-1)
  chunks.append(f'  0x{p:x}')
 s=' ||| ((\n'.join(chunks) + ') <<< 32768)'*47
 path.write_text('''import Rule30.Plan.Packed

/-!
One column per physical program cell. Within a column the bit at
index k belongs to program k. The subsequent kernel checks verify
the entire table on all sixteen input states.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

def dictionary : Nat :=
'''+s+'''

theorem dictionary.small : dictionary < 1 <<< (48*32768) := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Four
''')
if __name__=='__main__':write(planes(load()))
