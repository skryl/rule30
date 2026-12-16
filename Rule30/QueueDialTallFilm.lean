import Rule30.QueueDialRoll

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tall
open Vote (Bits)
def seed := 0x6be71ec8a7751764b8
def inspect (t : Nat) := Roll.atTime seed 71 t
def carry (v : Bits) (n : Nat) := Common.launch v%Common.span+Common.span*n

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

def key (v : Bits) : Nat :=
  if v.a then
    if v.b then (if v.c then 0x732 else 0x197a)
    else (if v.c then 0x12ea else 0x19c8)
  else
    if v.b then (if v.c then 0x1884 else 0x188b)
    else (if v.c then 0xa3f else 0xc3c)

def matchAt (v : Bits) (t : Nat) :=
  (List.range 13).all fun j => inspect t j==(key v).testBit j

theorem tested : Roll.check seed 71 71=true ∧
    (∀i:Fin 71, inspect 53104464 i.val=(Tri.code Common.anchor>>>10).testBit i.val) ∧
    (∀i:Fin 13,(Roll.build seed 71 (71-i.val)).P∣Common.cycle) ∧
    (∀a b c d : Bool, ∀i:Fin 16,
     matchAt ⟨a,b,c⟩ (carry ⟨d,b,c⟩ i.val)=
       (carry ⟨d,b,c⟩ i.val==Common.launch ⟨a,b,c⟩)) := by
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tall
