import Rule30.CopperForteResult

/-! A stationary two-column receiver. Left-permutivity sends temporal discrepancies east with a quantitative bound even in an arbitrary medium. -/
namespace Rule30.Copper.Bellows
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

/-- A violation of period thirteen in either of two adjacent columns.
The report is available at tick t+13. -/
def ring (x : Row) (b : Int) (t : Nat) :=
    run x (t+13) (b-1) ≠ run x t (b-1) ∨ run x (t+13) b ≠ run x t b

theorem next {x : Row} {b : Int} {t : Nat} (p : ring x (b-1) t) :
    ring x b t ∨ ring x b (t+1) := by
  apply Classical.byContradiction
  intro h
  simp only [ring,not_or,ne_eq,Decidable.not_not] at h
  rcases p with e|e
  · apply e
    have v := h.2.1
    rw [show t+1+13=t+13+1 by omega] at v
    change step (run x (t+13)) (b-1)=step (run x t) (b-1) at v
    unfold step at v
    rw [
      show b-1+1=b by omega,h.1.1,h.1.2] at v
    exact (show ∀a b c d, localRule a c d = localRule b c d → a=b by decide)
      _ _ _ _ v
  exact e h.1.1

/-- A discrepancy k cells west forces a report within the next k ticks.
It is immaterial what symbols intervene on the way. -/
theorem reaches {x : Row} {b : Int} {t : Nat} {k : Nat} (p : ring x (b-↑k) t) :
    ∃u,t≤u ∧ u≤t+k ∧ ring x b u := by
  induction k generalizing t with
  | zero => exact ⟨t,Nat.le_refl _,Nat.le_refl _,by simpa using p⟩
  | succ k ih =>
    rw [show b-↑(k+1:Nat)=b-↑k-1 by omega] at p
    rcases next p with h|h
    · obtain ⟨u,r,s,e⟩ := ih h
      exact ⟨u,r,by omega,e⟩
    obtain ⟨u,r,s,e⟩ := ih h
    exact ⟨u,by omega,by omega,e⟩

theorem quiet {x : Row} {b : Int} {p : Nat} (z : Lower x b p) (t : Nat)
    (v : ∀i<t+13,¬hit (run x i) b) : ¬ring x b t := by
  have a := Coupler.rhythm z t fun i h => v i (by omega)
  have c := (Coupler.rhythm z (t+13) v).phase (u:=p+t) (by omega)
  have w := (c 1).trans (a 1).symm
  exact fun e => e.elim (fun r => r w) (fun r => r (c.current.trans a.current.symm))

end Rule30.Copper.Bellows
