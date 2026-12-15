import Rule30.TwoExpandSignalEdit

namespace Rule30.Two.Expand.Signal
open Motion Reflect ReturnMemory
variable {x : Row} {b : Bool} {y : Tape} {k n w z : Nat}

/-! Any finite continuation can follow a pair of candidate dates.
At the common return time, the actual earlier-date choice is again
available in the register. -/

def elapsed : Scripted → Nat
  | [] => 0
  | a::r => (cmd a).ticks+elapsed r

def result : Scripted → Bool → Bool
  | [],b => b
  | a::r,b => result r ((cmd a).act b)

theorem append_live (p r : Scripted)
    (h : Live x 0 b (preload (p++r))) :
    Live (run x (elapsed p)) 0 (result p b) (preload r) := by
  induction p generalizing b x with
  | nil => exact h
  | cons a p ih =>
    rw [List.cons_append,preload] at h
    rw [elapsed,result,run_add]
    exact ih h.next

theorem extend (p r : Scripted) (d : peek r=.hold) (t : Nat) :
    Hit (p++r) b t ↔ Hit p b t ∨
      ∃ i, t=elapsed p+i ∧ Hit r (result p b) i := by
  induction p generalizing t b with
  | nil => simp [Hit,elapsed,result]
  | cons a p ih =>
    have e : peek (p++r)=peek p := by cases p;exact d;rfl
    rw [List.cons_append,Hit,e,Hit,elapsed,result]
    constructor
    · rintro (v|⟨j,q,h⟩)
      · exact Or.inl (Or.inl v)
      rcases (ih j).mp h with v|⟨i,g,v⟩
      · exact Or.inl (Or.inr ⟨j,q,v⟩)
      exact Or.inr ⟨i,by omega,v⟩
    rintro ((v|⟨i,q,v⟩)|⟨i,q,v⟩)
    · exact Or.inl v
    · exact Or.inr ⟨i,q,(ih _).mpr (Or.inl v)⟩
    exact Or.inr ⟨elapsed p+i,by omega,(ih _).mpr (Or.inr ⟨i,rfl,v⟩)⟩

theorem boundary (p : Scripted) (t : Nat) (h : Hit p b t) : t<elapsed p := by
  induction p generalizing t b with
  | nil => contradiction
  | cons a p ih =>
    have e : 0<(cmd a).ticks := by cases a <;> decide
    rw [elapsed]
    rcases h with ⟨g,_⟩|⟨i,q,v⟩
    · omega
    have l := ih i v
    omega

theorem clocks (p : Scripted) : clock p=elapsed p+358 := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [clock,elapsed,ih];omega

theorem carry (p r : Scripted) (t : Nat) (l : t<elapsed p+179)
    (h : Live x 0 b (preload (p++(.hold::r)))) :
    alarm.fires (run x t) ↔ Hit p b t := by
  rw [trace _ h,extend _ _ rfl,or_iff_left]
  rintro ⟨i,e,w⟩
  rw [Hit,show (cmd .hold).ticks=179 from rfl] at w
  rcases w with ⟨_,z,_⟩|⟨_,z,_⟩
  · contradiction
  omega

theorem reuse (p r : Scripted) (h : Live x 0 b (preload (p++(.hold::r)))) :
    Live (run x (elapsed p+179)) 0 (result p b) (preload r) := by
  have e := append_live p _ h
  rw [preload] at e
  have g := e.next
  rw [←run_add,show (cmd .hold).act (result p b)=result p b from Gate.holds _] at g
  exact g

end Rule30.Two.Expand.Signal
