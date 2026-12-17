import Rule30.TrackLyricWestProbeIndex

/-! Reading overlaps between the initial tape and surviving line.
Before exhaustion of the initial letters, their contributions coincide
at the current head. The fourth bit separates those double contributions
from ordinary generated letters. -/
namespace Rule30.TrackLyric.West.Probe
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1400000

def digit (h : Nat) := ((h-1)/8^(index h))%16
def read (h : Nat) : Option Bool :=
  let a := digit h
  if a=1 then none else some (decide (a=7 ∨ a=13))

variable {p : CTS.Program} {h k n : Nat} {w v : Word}

theorem quotient (e : h=Queue.body w+scale k v) :
    h/8^k=Queue.body (w.drop k)+(Queue.body v+1) := by
  induction k generalizing w h with
  | zero =>
    rw [Nat.pow_zero,Nat.div_one,List.drop_zero,e,scale,Nat.pow_zero,Nat.one_mul]
  | succ k ih =>
    rw [Digits.tailDrop,Nat.pow_succ',←Nat.div_div_eq_div_mul]
    exact ih (strip _ _ _ _ e).2

theorem parsed (e : h=Queue.body w+1+scale k v) :
    digit h=(Queue.body (w.drop k)+Queue.body v+1)%16 := by
  have b : h-1=Queue.body w+scale k v := by omega
  rw [digit,decoded e,quotient b,Nat.add_assoc]

theorem reading (e : h=Queue.body w+1+scale k (line p w k)) :
    read h=(line p w k).head? := by
  obtain ⟨z,a⟩ := Empty.tailPrefix p w k
  rw [read,parsed e,a]
  cases w.drop k with
  | nil =>
    rw [Queue.body,List.nil_append,Nat.zero_add]
    cases z with
    | nil => rfl
    | cons b z =>
      have := Queue.twice z
      cases b <;> simp [Queue.body] <;> omega
  | cons b u =>
    have r := Queue.twice u
    have s := Queue.twice (u++z)
    cases b <;> simp [Queue.body] <;> omega

theorem upper (a : Bool) (u : Word) :
    Queue.body (a::u)+1≤7*8^u.length := by
  induction u generalizing a with
  | nil => cases a <;> decide
  | cons b u ih =>
    have := ih b
    rw [Queue.body,List.length_cons,Nat.pow_succ]
    cases a <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

theorem field (e : h=Queue.body w+1+scale k v)
    (z : w≠[]) (r : w.length<k+v.length) (l : v≠[]) :
    Empty.width h=k+v.length := by
  have strict := Empty.strict (v:=w) 0 z
  rw [scale,Nat.pow_zero,Nat.one_mul,Nat.zero_add] at strict
  have u := West.range k v
  obtain ⟨a,v,rfl⟩ := List.exists_cons_of_ne_nil l
  rw [List.length_cons,←Nat.add_assoc] at r u ⊢
  have hi := Nat.mul_le_mul_left (8^k) (upper a v)
  rw [Nat.mul_left_comm _ 7,←Nat.pow_add] at hi
  rw [←scale] at hi
  have m := Nat.pow_le_pow_right (by decide : 0<8) (show w.length≤k+v.length by omega)
  rw [Nat.pow_succ] at u
  exact Empty.decodedWidth (by omega) (by rw [Nat.pow_succ];omega)

end Rule30.TrackLyric.West.Probe
