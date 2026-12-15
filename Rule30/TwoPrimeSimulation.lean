import Rule30.TwoPrime

/-!
A sufficient physical target for every finite two-counter machine.
Only the four exact operations ×2, ×3, ÷2 and ÷3 are used. A failure
on division keeps the amount and takes the zero exit. Instruction
counts and all intermediate physical samples are kept separate.
-/
namespace Rule30.Two.Prime
open Quotient (Alphabet)
variable {Q : Type}

theorem factors {x y a b : Nat} (e : pack x y=pack a b) : x=a ∧ y=b := by
  induction x generalizing a with
  | zero =>
    have l : a=0 := by
      apply Classical.byContradiction
      intro h
      have t := (testX a b).mpr h
      rw [← e,testX] at t
      exact t rfl
    subst a
    simp [pack] at e
    have t {a b : Nat} : 3^a≤3^b ↔ a≤b := Nat.pow_le_pow_iff_right (by decide : 1<3)
    exact ⟨rfl,Nat.le_antisymm (t.mp (Nat.le_of_eq e)) (t.mp (Nat.le_of_eq e.symm))⟩
  | succ x ih =>
    have l := (testX (x+1) y).mpr (by omega)
    rw [e,testX] at l
    cases a with
    | zero => contradiction
    | succ a =>
      rw [incX,incX] at e
      obtain ⟨r,k⟩ := ih (Nat.eq_of_mul_eq_mul_left (by decide : 0<2) e)
      exact ⟨by omega,k⟩

theorem injective {c d : Config Q} (h : encode c=encode d) : c=d := by
  obtain ⟨q,x,y⟩ := c
  obtain ⟨r,a,b⟩ := d
  obtain ⟨e,f⟩ := Prod.mk.inj h
  obtain ⟨u,v⟩ := factors f
  dsimp only at e u v
  rw [e,u,v]

/-- This is a reduction of the stationary-detector goal. It requires
a simulation for the restricted arithmetic orders as a hypothesis. -/
def lift {p : Q → Instr Q} {d : Detector}
    (h : Simulation (Quotient.next (program p)) (Quotient.done (program p)) d) :
    Realizes p d where
  Rel c z := h.Rel (encode c) z
  finish := fun {c _} g a => h.finish g ((legal p c).mpr a)
  advance := by
    intro c z g a
    obtain ⟨k,b,r,f⟩ := h.advance g (fun v => a ((legal p c).mp v))
    rw [action] at r
    exact ⟨k,b,r,f⟩

variable [DecidableEq Q] (alphabet : Alphabet Q) (p : Q → Instr Q) (c : Config Q)

def initial := Quotient.initial alphabet (program p) (encode c)
def table := Quotient.table alphabet (program p)
def clock := Quotient.clock (program p) (encode c)

theorem compiled (n : Nat) :
    iterateSource (step (table alphabet p)) (initial alphabet p c) (clock p c n)=
      initial alphabet p (iterateSource (step p) c n) := by
  rw [table,initial,clock,Quotient.compiled,trajectory]
  rfl

theorem target (n : Nat) :
    let w := iterateSource (step p) c n
    let v := iterateSource (step (table alphabet p)) (initial alphabet p c) (clock p c n)
    v.x=pack w.x w.y ∧ v.y=0 ∧ (stopped (table alphabet p) v ↔ stopped p w) := by
  have h := Quotient.boundary alphabet (program p) (encode c) n
  simp only [trajectory,legal] at h
  exact h

theorem correct :
    Halts (step p) (stopped p) c ↔
      Halts (step (table alphabet p)) (stopped (table alphabet p)) (initial alphabet p c) :=
  (equivalent p c).trans (Quotient.correct alphabet (program p) _)

theorem observed :
    let z := Ray.Field.board (Quotient.encode alphabet (program p) (encode c))
    Halts (step p) (stopped p) c ↔ ∃ k, Ruler.frame z.row (z.clock k) (z.tap 6)=true :=
  (equivalent p c).trans (Quotient.observed alphabet (program p) _)

end Rule30.Two.Prime
