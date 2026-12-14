import Rule30.CompassTritTail

/-!
The lowest ternary digit below two moves left one address and
increases by one. All preceding twos become zeros. At address zero
there is no space for the move and the low digit is dropped.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Trit
open Sweep (target)

theorem between {n : Nat} (h : 0<target n) :
    ¬(n.testBit 0=false ∧ n.testBit 2=false) := Sweep.gap h

theorem low {n : Nat} (h : target n=0) :
    code n=3*code (n/2)+(n.testBit 1).toNat := by
  obtain ⟨x,z⟩ := (edge n).mp h
  rw [head n,x,z];rfl

theorem close {n : Nat} (v : valid n) (h : target n=1) :
    valid (step n) ∧ code (step n)=code n+1 := by
  have a : 0<target n := by omega
  have b : target (n/2)=0 := by have := skip a;omega
  have e := ((entry n).mp v).1
  have g := between a
  have y : n.testBit 1=false := by rw [←h];exact (Sweep.valid n).1
  obtain ⟨p,r⟩ := cut ((entry n).mp v).2 b
  rw [low b,tail] at r
  rw [entry,head (step n),head n,down a,r,low b,tail,
    Sweep.lower (by omega),Sweep.lower (by omega),Sweep.upper (by omega),y]
  cases f : n.testBit 0 <;> cases z : n.testBit 2 <;>
    simp [accept,put,f,z,y,p] at e g ⊢ <;> omega

theorem far {n : Nat} (v : valid n) (a : 1<target n)
    (u : valid (step (n/2)) ∧ code (step (n/2))=code (n/2)+1) :
    valid (step n) ∧ code (step n)=code n+1 := by
  have e := ((entry n).mp v).1
  have g := between (by omega : 0<target n)
  rw [entry,head (step n),head n,down (by omega),u.2,
    Sweep.lower (by omega),Sweep.lower (by omega),Sweep.lower (by omega)]
  cases f : n.testBit 0 <;> cases y : n.testBit 1 <;> cases z : n.testBit 2 <;>
    simp [accept,put,f,z,y,u.1] at e g ⊢ <;> omega

theorem increment {n : Nat} (v : valid n) (a : 0<target n) :
    valid (step n) ∧ code (step n)=code n+1 := by
  have p (b n : Nat) (v : valid n) (h : 0<target n) (u : target n≤b) :
      valid (step n) ∧ code (step n)=code n+1 := by
    induction b generalizing n with
    | zero => omega
    | succ b ih =>
      by_cases t : target n=1
      · exact close v t
      have := skip h
      exact far v (by omega) (ih _ ((entry n).mp v).2 (by omega) (by omega))
  exact p _ n v a (Nat.le_refl _)

def act (c : Nat) (edge : Bool) := if edge then c/3 else c+1

theorem transition {n : Nat} (h : valid n) :
    valid (step n) ∧ code (step n)=act (code n) (decide (target n=0)) := by
  by_cases e : target n=0
  · rw [act,decide_eq_true e,if_pos rfl];exact cut h e
  rw [act,decide_eq_false e,if_neg (by decide)]
  exact increment h (by omega)

end Rule30.Rotor.Front.Pair.Compass.Trit
