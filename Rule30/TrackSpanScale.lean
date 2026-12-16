import Rule30.TrackSpanClosed

namespace Rule30.TrackSignal.Span
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Fast (Clock raw shape)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

/-! The smallest and largest set-bit indices of an absolute
age. The interior bits are unnecessary to these observations. -/

def rank (a : Nat) := Gray.index (a-1)

theorem bottom (j : Nat) (w : Word) : rank (age j w)=j := by
  refine Gray.selected (m:=body w+2) ?_
  have e := Nat.mul_pos (Nat.two_pow_pos j) (show 0<2*body w+5 by omega)
  rw [age,Nat.sub_add_cancel e,show 2*body w+5=2*(body w+2)+1 by omega]

theorem room {b : Bool} {w : Word} (l : Closed (b::w)) :
    2^(w.length+2)≤2*body (b::w)+5 ∧ 2*body (b::w)+5<2^(w.length+3) := by
  have h := (Queue.Binary.bounds (b::w)).1
  rw [List.length_cons] at h
  refine ⟨by rw [Nat.pow_succ 2 (w.length+1)];omega,?_⟩
  rcases l with e|⟨z,e⟩
  · cases e
  have d := congrArg List.length e
  rw [List.length_cons,List.length_append] at d
  have q : w.length=z.length := by simp at d;exact d
  have v := (Queue.Binary.bounds z).2
  have p := Nat.two_pow_pos z.length
  rw [Nat.pow_succ] at v
  rw [e,Queue.Binary.appended,show body [false]=1 from rfl,q,Nat.pow_add]
  omega

theorem highBit {v d : Nat} (l : 2^d≤v) (h : v<2^(d+1)) (j : Nat) :
    (2^j*v).log2=j+d := by
  have g := Nat.two_pow_pos j
  have q := Nat.ne_of_gt (Nat.mul_pos g (Nat.lt_of_lt_of_le (Nat.two_pow_pos d) l))
  have a : j+d≤(2^j*v).log2 :=
    (Nat.le_log2 q).mpr (by rw [Nat.pow_add];exact Nat.mul_le_mul_left _ l)
  have b : (2^j*v).log2<j+d+1 :=
    (Nat.log2_lt q).mpr (by rw [Nat.add_assoc,Nat.pow_add];exact Nat.mul_lt_mul_of_pos_left h g)
  omega

theorem top {b : Bool} {w : Word} (l : Closed (b::w)) (j : Nat) :
    (age j (b::w)).log2=j+(w.length+2) :=
  highBit (room l).1 (room l).2 j

theorem bare (j : Nat) : (age j []).log2=j+2 :=
  highBit (v:=5) (d:=2) (by decide) (by decide) j

end Rule30.TrackSignal.Span
