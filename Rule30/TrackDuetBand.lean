import Rule30.TrackDuetRead

namespace Rule30.TrackDuet
open ForwardLoom.B75.Meter
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
set_option Elab.async false
set_option maxHeartbeats 450000
open ForwardLoom.Spur (heads)
open Queue (skip production)
open TrackChorus (A Heard)


def plan (P : CTS.Program) (u : Word) (k : Nat) := scale*A P u k

def Ongoing (P : CTS.Program) (u : Word) := ∀k,line P u k≠[]

variable {P : CTS.Program} {u : Word} (q : Ongoing P u)

theorem schedule (P : CTS.Program) (u : Word) : Schedule (plan P u) := by
  constructor
  · intro k;exact Nat.dvd_trans (Nat.dvd_mul_left blockTime 8) (Nat.dvd_mul_right scale _)
  intro k
  have := TrackChorus.growth P u k
  have := Nat.two_pow_pos (3*k)
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by decide : 0<scale)

theorem separation (i k : Nat) (b : Bool) (v : Word) :
    launch (3*i) (b::v)<2^(3*k) ∨ 4*2^(3*k)<launch (3*i) (b::v) := by
  by_cases e : limit (3*i) (b::v)≤3*k
  · exact Or.inl (Nat.lt_of_lt_of_le (TrackNeedle.strict ..)
      (Nat.pow_le_pow_right (by decide) e))
  have r : 3*k+3≤limit (3*i) (b::v) := by unfold Queue.limit at *;omega
  have a := (TrackNeedle.full (3*i) (b::v)).1
  have d := Nat.pow_le_pow_right (by decide : 0<2) r
  rw [Nat.pow_add,show (2:Nat)^3=8 by decide] at d
  omega

include q in
theorem clear (k : Nat) : Band (plan P u) (unit k) := by
  rintro t a b ⟨i,rfl⟩
  obtain ⟨c,v,e⟩ := List.exists_cons_of_ne_nil (q i)
  unfold plan A unit at a b
  rw [e] at a b
  rcases separation i k c v with r|r
  · exact Nat.not_lt.mpr a (Nat.mul_lt_mul_of_pos_left r (by decide))
  rw [Nat.mul_left_comm] at b
  exact Nat.not_lt.mpr b (Nat.mul_lt_mul_of_pos_left r (by decide))

include q in
theorem early (k : Nat) : 5*unit k≤plan P u k := by
  obtain ⟨c,v,e⟩ := List.exists_cons_of_ne_nil (q k)
  rw [plan,A,e,address]
  have a := Nat.le_mul_of_pos_right (2*unit k)
    (show 0<1+c.toNat+4*body v by omega)
  omega

include q in
theorem measured {x : Row} {E : Nat} (g : Ready x (slot 0)) (l : Tail x E) (k : Nat) :
    read (before x (plan P u)) E (unit k) (plan P u k)=heads P u k := by
  obtain ⟨c,v,e⟩ := List.exists_cons_of_ne_nil (q k)
  rw [plan,A,e,heads,e,List.headD_cons]
  exact decode (schedule P u) g l k (clear q _) _ _

end Rule30.TrackDuet
