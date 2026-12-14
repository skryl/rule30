import Rule30.CompassTritIntervals

/-!
Cut a long interval at a full low-register reload. It then gives
consecutive complete passes of the same conditional instruction.
Both the starting high value and the number of passes can be taken
arbitrarily large on the same orbit.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Trit
open Gray (Words)
open Sweep (label target)

def loops (n d x cycles : Nat) :=
  free n (base d*cycles) ∧ code n=base d*x

theorem alignTime (d c s : Nat) :
    ∃ t x, t≤base d*(s+1) ∧ s<x ∧ c+t=base d*x := by
  let t := base d*(s+1)-c%base d
  have r := Nat.mod_lt c (positive d)
  have u := Nat.div_add_mod c (base d)
  have p : base d≤base d*(s+1) := by rw [Nat.mul_succ];omega
  refine ⟨t,c/base d+(s+1),by unfold t;omega,by have := Nat.zero_le (c/base d);omega,?_⟩
  rw [Nat.mul_add]
  unfold t
  omega

theorem repeated {n : Nat} (h : valid n) (limit d cycles : Nat) :
    ∃ a x, limit<a ∧ limit<x ∧ loops (label n a) d x cycles := by
  obtain ⟨r,p,w⟩ := recurring h limit (base d*(limit+1)+base d*cycles)
  obtain ⟨t,x,u,v,e⟩ := alignTime d (code (label n r)) limit
  refine ⟨r+t,x,by omega,v,?_⟩
  rw [Sweep.plus]
  refine ⟨?_,(addsUp (forever h r).1 w (by omega : t≤_)).trans e⟩
  intro i hi
  rw [←Sweep.plus]
  exact w _ (by omega)

theorem reload {n d x m : Nat} (v : valid n) (w : loops n d x m) {r : Nat} (p : r≤m) :
    registers d (label n (base d*r))=⟨x+r,base d-1⟩ := by
  have t := addsUp v w.1 (Nat.mul_le_mul_left (base d) p)
  rw [registers,t,w.2,←Nat.mul_add,decode,Nat.mul_div_cancel_left _ (positive d),
    Nat.mul_mod_right,Nat.sub_zero]

theorem body {n d x m : Nat} (v : valid n) (w : loops n d x m)
    {r i : Nat} (p : r<m) (a : i<base d) :
    let b := label n (base d*r+i)
    0<target b ∧ registers d b=⟨x+r,base d-1-i⟩ ∧
      ((registers d b).y=0 ↔ i+1=base d) := by
  have f := Nat.mul_le_mul_left (base d) (show r+1≤m from p)
  rw [Nat.mul_succ] at f
  have g : base d*r+i<base d*m := by omega
  have u := addsUp v w.1 (Nat.le_of_lt g)
  dsimp only
  have e : registers d (label n (base d*r+i))=⟨x+r,base d-1-i⟩ := by
    rw [registers,u,w.2,←Nat.add_assoc,←Nat.mul_add,decode,Nat.mul_add_div (positive d),
      Nat.div_eq_of_lt a,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt a]
  rw [e]
  dsimp only
  have := w.1 _ g
  simp [this]
  omega

end Rule30.Rotor.Front.Pair.Compass.Trit
