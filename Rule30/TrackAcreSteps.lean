import Rule30.TrackAcreFragments

/-! A short witness for the western neighbor values. Each nibble
is checked by evolving four proposed bits and the fixed flank for
39 ordinary ticks. The initial four are part of the literal command. -/
namespace Rule30.TrackAcre
open Rule30.Two.Feedback.Five
open Rule30.Two.Feedback.Control
open Packet Plan.Packed
set_option Elab.async false
set_option maxRecDepth 4000

private def digits4 (a : Bool) : Nat :=
  if a then
    0x6b054589437387d2137572f9e54fbc17750864468ff8bb66b3a54079b2728e4d2c9adde5b6f683bc8eac65ed5c988e88894dae8aea6eb3e67ae1cc8999764210b5af93a64ba5964a4cd6e3362f0b2803bd04a4b013e6e928d72edffa7f7b34c5eaa2faa611759962611faa08029ffea89182449b1a203f2c6a1ee7122bbd1a3682fe4e1707e72a270b35ea4c34c5d262f0c
  else
    0xa1aef80089ad7c2cb8aea9503ef244cc9aa7cdfd307773896a19fa942cdc14f1f245272e0c2c7b047203da65c63633674181542017b6090c906c273274ecf9da6d574b18e62b3da2f43c4cd981a7a3ab15e91d6e8b3f45d71a87000481a6de6e533f237eabeb62ad8af311c4fe104460591cda6087fa93e1c7d04bab8257e78f4f5191ccd969b3fab4ad63a4ac2f5a8b7f4

def nibble (m : Nat) (a : Bool) := (digits4 a >>> (4*m)) &&& 15
def packet (m : Nat) (a : Bool) := join 1 4 (nibble m a) (fragment m)

set_option maxHeartbeats 8000000 in
theorem forward (m : Fin 290) (a : Bool) :
    agree 4 (evolve (packet (m.val+1) a) 39) (nibble m.val a)=true := by
  decide +revert +kernel

theorem nibble_head (a : Bool) : Has (vista 0 a) (-4) 4 (nibble 0 a) := by
  have h : Has (slot a Dwell.profile) (-19) 19 (code a) := by
    have p : (Dense.cmd (code a)).Safe := Dense.shielded (by decide +revert +kernel)
    exact (Routing.Op.ready p _).1
  have k : ∀b : Bool,∀i : Fin 4,(nibble 0 b).testBit i.val=(code b).testBit (15+i.val) :=
    by decide +kernel
  intro i u
  rw [k _ ⟨i,u⟩,h _ (by omega),vista,if_pos (by omega)]
  rw [show (-19:Int)+↑(15+i:Nat)= -4+i-57*↑(0:Nat) by omega]
  rfl

end Rule30.TrackAcre
