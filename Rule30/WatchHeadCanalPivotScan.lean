import Rule30.WatchHeadCanalPivotGap

/-! One length-only scan. If every open input is high, shift one
terminator gap backwards. The next intact column is then high,
and every ordinary missing U has a high representative there.
The complementary half-period forces the search to finish. -/
namespace Rule30.SparseTag.Octet.Pivot
set_option maxRecDepth 4500

def lowAt (n j : Nat) :=
  (List.range (n+1)).find? fun i => !(atPhaseIndex n (stagePhase n j) (missing n i))
def search (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let r := search n k
    if (lowAt n r).isNone then k+1 else r
def stop (n : Nat) := search n (turns n)
def selected (n : Nat) := (lowAt n (stop n)).getD n
def alignment (n : Nat) := stagePhase n (stop n)
def signal (n : Nat) (w : Bits) := atPhaseIndex n (alignment n) w

variable (n : Nat)

theorem absent (j : Nat) (h : (lowAt n j).isNone=true) (i : Nat) (v : i≤n) :
    atPhaseIndex n (stagePhase n j) (missing n i)=true := by
  have e : lowAt n j=none := Option.isNone_iff_eq_none.mp h
  have r := List.find?_eq_none.mp e i (List.mem_range.mpr (by omega))
  simpa using r

theorem carries (k : Nat) (l : k≤turns n) :
    let j := search n k
    let r := stagePhase n j
    ((lowAt n j).isNone=true → j=k) ∧
    mark n r=true ∧ ∀i<n,present n i=true → exposedAt n r i=true := by
  induction k with
  | zero =>
    dsimp only [search]
    refine ⟨fun _ => rfl,?_,?_⟩
    · rw [mark,firstPhase,high]
    intro i _ h
    rw [exposedAt,firstPhase,firstPhase];exact h
  | succ k ih =>
    have g := ih (by omega)
    dsimp only [search]
    split
    · rename_i h
      have s : (lowAt n k).isNone=true := by rwa [g.1 h] at h
      refine ⟨fun _ => rfl,?_,?_⟩
      · rw [←openMark n (by omega)]
        exact absent n _ s _ (Nat.le_refl _)
      intro i v _
      have e := absent n _ s i (Nat.le_of_lt v)
      rw [shift n i (by omega),closedEq,if_pos v] at e
      rw [exposedAt,e,Bool.true_or]
    rename_i h;exact ⟨fun q => False.elim (h q),g.2⟩

theorem high : signal n (intact n)=true := (carries n _ (Nat.le_refl _)).2.1

theorem retains (i : Nat) (l : i<n) (p : present n i=true) :
    signal n (defect n i false)=true ∨ signal n (defect n i true)=true :=
  by rw [←Bool.or_eq_true]; exact (carries n _ (Nat.le_refl _)).2.2 i l p

theorem low : selected n≤n ∧ signal n (missing n (selected n))=false := by
  have g := carries n (turns n) (Nat.le_refl _)
  have e : (lowAt n (stop n)).isNone≠true := by
    intro h
    have a : stop n=turns n := g.1 h
    have b : mark n (stagePhase n (stop n))=true := g.2.1
    rw [a,lastPhase] at b
    cases b
  rw [selected]
  cases u : lowAt n (stop n) with
  | none => exact False.elim (e (by rw [u];rfl))
  | some i =>
    have a := List.mem_range.mp (List.mem_of_find?_eq_some u)
    have b := List.find?_some u
    exact ⟨Nat.le_of_lt_succ a,by simpa using b⟩

end Rule30.SparseTag.Octet.Pivot
