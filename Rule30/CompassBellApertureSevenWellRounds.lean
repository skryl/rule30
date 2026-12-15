import Rule30.CompassBellApertureSevenWellData

namespace Rule30.Watched.Control.Seven.Edge.Well
open Tag Token
open Scan (Digit Line accum carry)

def board (k m : Nat) (t : Time) (x : Line) (r : Nat := 0) :=
  first (Scan.period k) m t (Scan.stage r) x (Scan.power Scan.P x r)

variable {P : Profile} (σ : Engine P)

theorem advanceClock (k m : Nat) (t : Time) (x : Line) (r : Nat) (h : r+1<Scan.period k) :
    let b := decide (r+2=Scan.period k)
    ProgressBy σ 0 (board k m t x r) (Scan.mode b)
      (second (Scan.period k) m t (Scan.stage (r+1)) x (Scan.power Scan.P x r) b) := by
  have a : Scan.phase (accum (Scan.stage r) (Scan.period k))=Scan.mode (decide (r+2=Scan.period k)) := by
    have u : accum (Scan.stage r) (Scan.period k)=Scan.stage (r+1) (Scan.period k-1) := by
      rw [show ∀ m, 0<m → accum (Scan.stage r) m=Scan.P (Scan.stage r) (m-1) by
        rintro (_|u) l;omega;rfl]
      · rfl
      have := Scan.positive k;omega
    rw [u,Scan.last k r h]
    by_cases e : r+2=Scan.period k <;> simp [e] <;> rfl
  exact progress σ (clockPass σ a _ _ _ _) (by simp [board,first];omega)

theorem nextRound (k m : Nat) (t : Time) (x : Line) (r : Nat) (h : r+2<Scan.period k) :
    ProgressBy σ 0 (board k m t x r) 0 (board k m t x (r+1)) := by
  have a := advanceClock σ k m t x r (by omega)
  dsimp only at a
  rw [decide_eq_false (by omega : ¬r+2=Scan.period k)] at a
  have b := progress σ (continueScan σ (Scan.period k) m t (Scan.stage (r+1)) x (Scan.power Scan.P x r))
    (by simp [second];omega)
  have c := progress σ (again σ (Scan.period k) m t (Scan.stage (r+1)) x (Scan.P (Scan.power Scan.P x r))
    (carry false (accum (Scan.power Scan.P x r) m))) (by simp [board,third];omega)
  exact (a.trans b).trans c

def lastPhase (k m : Nat) (x : Line) := carry true (accum (Scan.power Scan.P x (Scan.period k-2)) m)

theorem rounds {m k : Nat} (l : m≤2^k) (t : Time) (x : Line) :
    ProgressBy σ 0 (board k m t x) (lastPhase k m x)
      (issued σ (Scan.period k) m t x (lastPhase k m x)) := by
  have a (d : Nat) (e : d≤Scan.period k-2) :
      ProgressBy σ 0 (board k m t x (Scan.period k-2-d)) (lastPhase k m x)
        (issued σ (Scan.period k) m t x (lastPhase k m x)) := by
    have := Scan.positive k
    induction d with
    | zero =>
      have b := advanceClock σ k m t x (Scan.period k-2) (by omega)
      dsimp only at b
      rw [decide_eq_true (by omega : Scan.period k-2+2=Scan.period k)] at b
      exact b.trans (progress σ (issueScan σ l t (Scan.stage (Scan.period k-2+1)) x) (by simp [second];omega))
    | succ d ih =>
      have b := nextRound σ k m t x (Scan.period k-2-(d+1)) (by omega)
      rw [show Scan.period k-2-(d+1)+1=Scan.period k-2-d by omega] at b
      exact b.trans (ih (by omega))
  simpa only [Nat.sub_self] using a (Scan.period k-2) (Nat.le_refl _)

end Rule30.Watched.Control.Seven.Edge.Well
