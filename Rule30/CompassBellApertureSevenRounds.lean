import Rule30.CompassBellApertureSevenData

/-!
There are exactly N−1 rounds of three tape scans before a data
update, with N the length of the clock. The intermediate scans have
no marked instruction. An accepted gate emits a genuine CTS alarm.
-/
namespace Rule30.Watched.Control.Seven.Scan
open Tag Token

def board (k m : Nat) (t : Time) (x : Line) (r : Nat := 0) :=
  first (period k) m t (stage r) x (power P x r)

variable (σ : Scheme)

theorem advanceClock (k m : Nat) (t : Time) (x : Line) (r : Nat) (h : r+1<period k) :
    let b := decide (r+2=period k)
    ProgressBy σ 0 (board k m t x r) (mode b)
      (second (period k) m t (stage (r+1)) x (power P x r) b) := by
  have a : phase (accum (stage r) (period k))=mode (decide (r+2=period k)) := by
    have u : accum (stage r) (period k)=stage (r+1) (period k-1) := by
      rw [show ∀ m, 0<m → accum (stage r) m=P (stage r) (m-1) by
        rintro (_|u) l;omega;rfl]
      · rfl
      have := positive k;omega
    rw [u,last k r h]
    by_cases e : r+2=period k <;> simp [e] <;> rfl
  exact progress σ (clockPass σ a _ _ _ _) (by simp [board,first];omega)

theorem nextRound (k m : Nat) (t : Time) (x : Line) (r : Nat) (h : r+2<period k) :
    ProgressBy σ 0 (board k m t x r) 0 (board k m t x (r+1)) := by
  have a := advanceClock σ k m t x r (by omega)
  dsimp only at a
  rw [decide_eq_false (by omega : ¬r+2=period k)] at a
  have b := progress σ (continueScan σ (period k) m t (stage (r+1)) x (power P x r))
    (by simp [second];omega)
  have c := progress σ (again σ (period k) m t (stage (r+1)) x (P (power P x r))
    (carry false (accum (power P x r) m))) (by simp [board,third];omega)
  exact (a.trans b).trans c

def lastPhase (k m : Nat) (x : Line) := carry true (accum (power P x (period k-2)) m)

theorem rounds {m k : Nat} (l : m≤2^k) (t : Time) (x : Line) :
    ProgressBy σ 0 (board k m t x) (lastPhase k m x)
      (issued σ (period k) m t x (lastPhase k m x)) := by
  have a (d : Nat) (e : d≤period k-2) :
      ProgressBy σ 0 (board k m t x (period k-2-d)) (lastPhase k m x)
        (issued σ (period k) m t x (lastPhase k m x)) := by
    have := positive k
    induction d with
    | zero =>
      have b := advanceClock σ k m t x (period k-2) (by omega)
      dsimp only at b
      rw [decide_eq_true (by omega : period k-2+2=period k)] at b
      exact b.trans (progress σ (issueScan σ l t (stage (period k-2+1)) x) (by simp [second];omega))
    | succ d ih =>
      have b := nextRound σ k m t x (period k-2-(d+1)) (by omega)
      rw [show period k-2-(d+1)+1=period k-2-d by omega] at b
      exact b.trans (ih (by omega))
  simpa only [Nat.sub_self] using a (period k-2) (Nat.le_refl _)

theorem foundBy {m k : Nat} (l : m≤2^k) {t : Time} {x : Line} {i : Nat}
    (h : i<m) (b : probe σ t x i=true) : (scanner σ).reach 0 (board k m t x) :=
  (rounds σ l t x).push (marked σ h b _ _)

theorem refreshBy {m k : Nat} (l : m≤2^k) {t : Time} {x : Line}
    (b : ∀ i<m,probe σ t x i=false)
    (tail : ∀ i<σ.extra,produceBy σ t x (m+i)=σ.fill t i) :
    ProgressBy σ 0 (board k m t x) 0 (board (k+1) (m+σ.extra) (t+1) (produceBy σ t x)) := by
  have a := rounds σ l t x
  rw [notMarked σ b _ _ tail,←twice] at a
  exact a.trans (progress σ (again σ _ _ _ _ _ _ _) (by simp [board,third];omega))

theorem found {m k : Nat} (l : m≤2^k) {t : Time} {x : Line} {i : Nat}
    (h : i<m) (b : trip t x i=true) : chip.reach 0 (board k m t x) :=
  foundBy plain l h b

theorem refresh {m k : Nat} (l : m≤2^k) {t : Time} {x : Line}
    (b : ∀ i<m,trip t x i=false)
    (end0 : produce t x m=0) (end1 : produce t x (m+1)=0) :
    Progress 0 (board k m t x) 0 (board (k+1) (m+2) (t+1) (produce t x)) := by
  apply refreshBy plain l b
  change ∀ i<2, produce t x (m+i)=0
  intro i h
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · exact end0
  exact end1

end Rule30.Watched.Control.Seven.Scan
