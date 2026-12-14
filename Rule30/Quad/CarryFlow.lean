import Rule30.Quad.CarryLink

/-!
A link between consecutive detector readings. In the first comparison,
a replacement at the earlier reading sets the physical input at the
later controller. In the second comparison, a change only at this
input reverses the later reading. The actual intermediate value is
the earlier result or its complement.
-/
namespace Rule30.Quad.Carry
open Compact (processor AtRead alarm)
open Fresh (assign)
open Station (Ready)
open Parity (seed date)

variable {x : Row} {a n t m : Nat} {j : Int} {b : Bool}

def edge (x : Row) := Used x 241 1 false ∨ Used x 240 3 true

theorem eligible (h : AtRead x) (r : x 1=false ∨ run x 272 1=true) : edge x := by
  cases p : run x 272 1
  · exact Or.inr (negativeLink h (r.resolve_right (by rw [p];decide)) p)
  exact Or.inl (positiveLink h p)

theorem Used.effects (u : Used x t j b) :
    let v := after x t j
    (alarm.fires v ↔ ¬alarm.fires (run x 272)) ∧
    Ready (run v 237) processor (run x 272 1) ∧ Parity.Window (run v 271) :=
  ⟨u.2.2.detector,u.2.2.restore⟩

def sample (a i : Nat) := run (seed a) (date i)

theorem valid (a i : Nat) : AtRead (sample a i) := by
  rw [sample,date,run_add,Parity.whole]
  exact (Parity.prepared _).read.1

theorem progress (a i : Nat) : run (sample a i) 272=sample a (i+1) := by
  rw [sample,sample,←run_add,show date i+272=date (i+1) by unfold date;omega]

theorem before (a i : Nat) :
    run (sample a i) 240 3=(!(sample a i 1)) ∧
    run (sample a i) 241 1=sample a i 1 :=
  transmitted (valid a i)

theorem flag (a i : Nat) : alarm.fires (sample a i) ↔ sample a i 1=true := by
  rw [Compact.fires,and_iff_right (valid _ _).marker]

theorem silent (q : ¬alarm.fires (sample a n)) : edge (sample a n) := by
  apply eligible (valid _ _)
  left
  cases p : sample a n 1
  · rfl
  exact (q ((flag _ _).mpr p)).elim

theorem positiveAfter (q : alarm.fires (sample a (n+1))) : edge (sample a n) := by
  apply eligible (valid _ _)
  exact Or.inr (by rw [progress];exact (flag _ _).mp q)

theorem consecutive (a n : Nat) : edge (sample a n) ∨ edge (sample a (n+1)) := by
  by_cases q : alarm.fires (sample a (n+1))
  · exact Or.inl (positiveAfter q)
  exact Or.inr (silent q)

theorem uninterrupted (a n : Nat) (q : ∀ i<n, ¬alarm.fires (sample a i)) :
    ∀ i<n, edge (sample a i) := fun i hi => silent (q i hi)

theorem noHalt (h : ¬Halts Parity.next Tap.done a) (n : Nat) : edge (sample a n) := by
  apply silent
  exact fun q => h ((Parity.correct a).mpr ⟨date n,q⟩)

theorem continuous (q : ¬alarm.fires (sample a n)) (p v : Bool) :
    AtRead (issued (sample a n) p v) ∧
      issued (sample a n) p v 1=gate p v (sample a (n+1) 1) := by
  have e : sample a n 1=false := by
    cases u : sample a n 1
    · rfl
    exact (q ((flag _ _).mpr u)).elim
  rw [←progress]
  exact nextGate (valid _ _) e p v

theorem nor (h₀ : ¬alarm.fires (sample a n)) (h₁ : ¬alarm.fires (sample a (n+1))) (p v : Bool) :
    issued (sample a n) p v 1=(!(p || v)) := by
  rw [(continuous h₀ p v).2,gate]
  have e : sample a (n+1) 1=false := by
    cases u : sample a (n+1) 1
    · rfl
    exact (h₁ ((flag _ _).mpr u)).elim
  rw [e]
  cases p <;> cases v <;> rfl

end Rule30.Quad.Carry
