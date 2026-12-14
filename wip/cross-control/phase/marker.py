import sys
sys.path.insert(0,'radius')
from quad_shuttle import *
front=controller(3)>>1
w=6810
x=front
r=[]
for t in range(2270):
 r.append(x>>(w-1-t-2302)&(2**32-1))
 x=evolve(x,1)
print('unique at 811?',hex(r[811]),r.count(r[811]))
field=[0]
for _ in range(2):
 field=stage(stage(field,*NEAR),*FAR)
reverse=int(''.join(map(str,field[:-1])),2)
print('reverse',hex(reverse>>(4540-2303)&(2**32-1)))
with open('phase/Rule30/Quad/ShuttleLiteral.lean','w') as f:
 print(f'''import Rule30.Quad.ShuttleWire
import Rule30.Quad.ShuttleRead

namespace Rule30.Quad.Shuttle.Mux
open WireWord

def initialBits : Nat := {hex(front)}
def secondBits : Nat := {hex(reverse)}

set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

theorem primary : Known (wire near far 0) 6810 initialBits := by
  apply confirm near far 3 _ _ rfl
  decide +kernel

theorem secondary : Known (wire far near 0) 4540 secondBits := by
  apply confirm far near 2 _ _ rfl
  decide +kernel

end Rule30.Quad.Shuttle.Mux''',file=f)
