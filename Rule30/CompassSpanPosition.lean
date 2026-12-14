import Rule30.CompassSpanStation

/-!
The low end of the same width supplies the pop address. The
observer need not carry a step counter between commands.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Span
open Pulse (Word)
open CTS (Program)

def position (W P : Nat) := Gray.index (W/(2*P)-1)

theorem lowBinary {p : Program} {j B : Nat} {w : Word}
    (h : covers (Queue.install p j w) B) :
    position (width (Queue.install p j w) B) (Queue.panel p).P=j := by
  have z : 0<(Queue.panel p).P := Nat.lt_of_le_of_lt (Nat.zero_le _) (Queue.timely _)
  rw [position,binaryWidth h,←Nat.mul_assoc,Nat.mul_div_cancel_left _
    (Nat.mul_pos (by decide) z),Queue.launch,Nat.add_sub_cancel]
  exact (Queue.selected ..).symm

theorem lowHex {j B : Nat} {w : Word} (h : covers (Ring.row j w) B) :
    position (width (Ring.row j w) B) 32=4*j := by
  rw [position,hexWidth h,show 2*32=64 from rfl,Nat.mul_div_cancel_left _ (by decide)]
  have f := Ring.shape w
  have p := Nat.mul_pos (Ring.positive j) (Nat.succ_pos (Ring.body w))
  apply Eq.symm
  apply (Turn.address (k:=Ring.body w/2) _).1
  rw [Ring.launch,Nat.sub_add_cancel p,show 2*(Ring.body w/2)=Ring.body w by omega]
  rfl

theorem tailBinary (p : Program) (j : Nat) (b : Bool) (w : Word) :
    leading (2*((Queue.panel p).P*Queue.launch j (b::w)))=
      (Queue.panel p).P*2^(Queue.limit (j+3) w) := by
  rw [binary,Queue.consLimit]

theorem tailHex (j : Nat) (b : Bool) (w : Word) :
    leading (64*Ring.launch j (b::w))=512*Ring.scale (j+1+w.length) := by
  rw [hex,List.length_cons,show j+(w.length+1)=j+1+w.length by omega]

end Rule30.Rotor.Front.Pair.Compass.Span
