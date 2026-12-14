import sys
from q15lag import *
s=next(p for p in map(str.split,open(sys.argv[1]))if p[:2]==['pair',sys.argv[2]])
j=int(s[2])
y=int(s[3],0);z=y^(1<<j)
x0=min(y,z);x1=max(y,z)
n0=sim(x0,100);n1=sim(x1,100)
print(j+1,n0,n1,max(y,z).bit_length(),flush=True)
p='arrival/Rule30/QuickMixerLate.lean'
with open(p,'w')as f:
 def o(s):print(s,file=f)
 o(f'''import Rule30.QuickMixerArrival
namespace Rule30.Quick.Seven.Mixer
def storedWord (b : Bool) : Nat :=
  {hex(x0)} ||| (b.toNat <<< {j})
def index (b : Bool) := if b then {n1} else {n0}
set_option maxRecDepth 9000
set_option maxHeartbeats 10000000

theorem measured : ∀ b : Bool, check (Sampler.resume (storedWord b)) (index b)=true := by
  decide +kernel

end Rule30.Quick.Seven.Mixer''')
