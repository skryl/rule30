import Rule30.CompassSpanBinary
import Rule30.CompassSpanHex

/-!
Complete readout of a designated launch. This inverse is separate
from the probes which choose the next launch. A valid observation
time is essential, even if the width happens to decode correctly.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Span
open CTS (Config Program)
open Pulse (Word)
open Plan (Target)

def unpack (base last : Nat) (bit : Nat → Bool) (n : Nat) : Word :=
  if h : n≤last then []
  else bit n :: unpack base last bit (n/(base+2))
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

def content (W P : Nat) := W/(2*P)/2^(position W P)-1

namespace Binary

def tape (n : Nat) := unpack 6 0 (fun a => decide (a%8=6)) n

theorem restored (w : Word) : tape (Queue.body w)=w := by
  induction w with
  | nil => rw [tape,Queue.body,unpack,dif_pos (by decide)]
  | cons b w ih =>
    unfold tape at *
    rw [unpack,Queue.body,dif_neg (by omega),show
      (4+2*b.toNat+8*Queue.body w)/(6+2)=Queue.body w by cases b <;>
        simp [Bool.toNat] <;> omega,ih]
    cases b <;> simp [Bool.toNat] <;> omega

def decode (size P W : Nat) : Nat × Word :=
  (position W P/3%size,tape (content W P))

theorem recover {p : Program} {c : Config p} {x : Row} {B : Nat} (h : Queue.State c x)
    (g : covers x B) :
    decode p.size (Queue.panel p).P (width x B)=(c.phase.val,c.tape) := by
  obtain ⟨j,a,rfl⟩ := h
  have u : 0<(Queue.panel p).P := Nat.lt_of_le_of_lt (Nat.zero_le _) (Queue.timely _)
  rw [decode,content,lowBinary g,binaryWidth g,←Nat.mul_assoc,Nat.mul_div_cancel_left _
    (Nat.mul_pos (by decide) u),Queue.formula,Nat.mul_div_cancel_left _
    (Nat.two_pow_pos _),Nat.add_sub_cancel,restored,a]
  rfl

end Binary

namespace Hex

def tape (n : Nat) := unpack 14 12 (fun a => decide (a%13=9)) n

theorem restored (w : Word) : tape (Ring.body w)=w := by
  induction w with
  | nil => rw [tape,Ring.body,unpack,dif_pos (by decide)]
  | cons b w ih =>
    have z := Ring.large (v:=b::w) (by simp)
    have d := Ring.digits b w.head?
    have f : Ring.body (b::w)/(14+2)=Ring.body w := by rw [Ring.body];omega
    unfold tape at *
    rw [unpack,dif_neg (by omega),f,ih,Ring.reduced,List.head?_cons]
    cases b <;> rfl

def decode (W : Nat) : Nat × Word :=
  (position W 32/4%3,tape (content W 32))

theorem recover {p : Target} {c : Config p.prog} {x : Row} {B : Nat}
    (h : Ring.State (p:=p) c x) (g : covers x B) :
    decode (width x B)=(c.phase.val,c.tape) := by
  obtain ⟨j,a,rfl⟩ := h
  rw [decode,content,lowHex g,hexWidth g,Nat.mul_div_cancel_left _ (by decide),
    show 2*32=64 from rfl,Nat.mul_div_cancel_left _ (by decide),
    Ring.launch,Ring.scale,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
    Nat.add_sub_cancel,restored,a]

end Hex
end Rule30.Rotor.Front.Pair.Compass.Span
