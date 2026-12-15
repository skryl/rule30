import Rule30.CompassBellApertureSevenShoalStamp

namespace Rule30.Watched.Control.Seven.Edge.Shoal
open Well
open Tag Well.Token
open Scan (Digit Line accum carry final binary bit tag recover)

def board (k m : Nat) (t : Stamp) (x : Line) (r : Nat := 0) :=
  first (Scan.period k) m t (Scan.stage r) x (Scan.power Scan.P x r)

variable {P : Profile} (σ : Engine P)

theorem advanceClock (k m : Nat) (t : Stamp) (x : Line) (r : Nat) (h : r+1<Scan.period k) :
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

theorem nextRound (k m : Nat) (t : Stamp) (x : Line) (r : Nat) (h : r+2<Scan.period k) :
    ProgressBy σ 0 (board k m t x r) 0 (board k m t x (r+1)) := by
  have a := advanceClock σ k m t x r (by omega)
  dsimp only at a
  rw [decide_eq_false (by omega : ¬r+2=Scan.period k)] at a
  have b := progress σ (continueScan σ (Scan.period k) m t (Scan.stage (r+1)) x (Scan.power Scan.P x r))
    (by simp [second];omega)
  have c := progress σ (again σ (Scan.period k) m t (Scan.stage (r+1)) x (Scan.P (Scan.power Scan.P x r))
    (carry false (accum (Scan.power Scan.P x r) m))) (by simp [board,third];omega)
  exact (a.trans b).trans c


theorem rounds {m k : Nat} (l : m≤2^k) (t : Stamp) (x : Line) :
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

theorem reset {P : Profile} (σ : Engine P) (k m : Nat) (t : Stamp) (y : Line) {u : Tape} {ev : Event}
    (h : Via σ ev 1 u 1 (cells m (fun i => copyTo (t i) (y i)))) :
    Journey σ ev
      ((scanner σ).state 1 (cells (Scan.period k) (fun i => ki (Scan.clock i))++[si]++
        u++[ei 28 1])) ((scanner σ).state 0 (board k m t y)) := by
  have a := Well.copy σ (Scan.period k) 1 (fun i => ki (Scan.clock i)) (fun i => kc (Scan.clock i))
    (fun i => hold σ 1 (ki (Scan.clock i)) (by simp) rfl)
  have u : (scanner σ).Pass 1 [si] 1 [sc] := hold σ 1 si (by simp) rfl
  have v : (scanner σ).Pass 1 [ei 28 1] 0 [ec 28] := item σ 1 (ei 28 1) (by simp)
  exact ((h.pre (via (a.append u))).post (via v)).run

end Rule30.Watched.Control.Seven.Edge.Shoal
