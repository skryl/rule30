import Rule30.BobbinStationAudit
import Rule30.BobbinStationBefore

/-!
The fixed detector observes a finite program once or stays silent
forever, including during an arbitrarily long approach from the west.
-/
namespace Rule30.Quad.Command.BobbinStation.Home
open Flight (Blank span site)
set_option Elab.async false
set_option maxHeartbeats 1500000

theorem audited {x : Row} {a : Nat} {b : Bool} {n : Nat} (h : Packed x a)
    (ok : audit a b n=true) (t : Nat) (lt : t<n) :
    Pair.detector.fires (run x t) ↔ n=t+23147 ∧ b=true := by
  induction n generalizing x a t with
  | zero => omega
  | succ n ih =>
    rw [audit,Bool.and_eq_true,beq_iff_eq] at ok
    cases t with
    | zero =>
      rw [run,h.alarm,ok.1,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨fun e => ⟨by omega,e.1⟩,fun e => ⟨e.2,by omega⟩⟩
    | succ t =>
      rw [show t+1=1+t by omega,run_add]
      have e : Packed (run x 1) (forward a) := h.later 1
      rw [ih e ok.2 _ (by omega)]
      exact and_congr (by omega) Iff.rfl

theorem ordinary (p q : Bool) (t : Nat) :
    Pair.detector.fires (run (row p q) t) ↔ t=6256 ∧ (p && q)=true := by
  by_cases c : t<29403
  · rw [audited (entry p q) (checked p q) t c]
    exact and_congr (by omega) Iff.rfl
  exact iff_of_false (closed (entry p q).1 t (by omega)) (by omega)

def startRow (m n : Nat) (p q : Bool) := Flight.launch (row p q) 62 (span m n)

theorem approaching (m n : Nat) (p q : Bool) (t : Nat) :
    Pair.detector.fires (run (startRow m n p q) t) ↔
      t=span m n+6256 ∧ (p && q)=true := by
  have a := Flight.arrival (blank p q) (span m n)
  rw [startRow]
  by_cases e : t<span m n
  · exact iff_of_false (early (Flight.clear _ _ _) a t e) (by omega)
  rw [show t=span m n+(t-span m n) by omega,run_add,a,ordinary]
  exact and_congr (by omega) Iff.rfl

theorem backgrounds (m n : Nat) (p q : Bool) :
    HiddenTile.Restart.Past (startRow m n p q) (-6528-4*↑(span m n)) ∧
    Blank (startRow m n p q) (62-↑(span m n)) :=
  ⟨Flight.quiet (past p q) (by decide) _,Flight.clear _ _ _⟩

/-- The whole leading segment used by the first local decision
has just two literal input positions. -/
theorem literals (m n : Nat) (bound : 6352≤m) (p q : Bool) :
    let x := startRow m n p q
    x (7-↑(span m n))=p ∧ x (8-↑(span m n))=q ∧
    ∀ r s (i : Int), -6289-↑(span m n)≤i → i≠7-↑(span m n) → i≠8-↑(span m n) →
      x i=startRow m n r s i := by
  have e (a b : Bool) (i : Int) (hi : -6289≤i) :
      startRow m n a b (i-↑(span m n))=row a b i := by
    have w := Flight.replay (blank a b) m n 0 0 i (by omega)
    simpa [startRow,site,span,run] using w
  dsimp only
  refine ⟨(e p q _ (by decide)).trans (start p q).1,
    (e p q _ (by decide)).trans (start p q).2.1,?_⟩
  intro r s i lo a b
  rw [show i=i+↑(span m n)-↑(span m n) by omega,
    e p q _ (by omega),e r s _ (by omega)]
  exact (start p q).2.2 _ _ _ (by omega) (by omega)

end Rule30.Quad.Command.BobbinStation.Home
