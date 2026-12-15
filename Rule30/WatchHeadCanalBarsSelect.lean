import Rule30.WatchHeadCanalBarsChoose

/-! Complementary backward scanning secures a genuine unmarked
low with all later checks passing. Each selected phase still sees
all promised high-decoy positions from the nested masks. -/
namespace Rule30.SparseTag.Square.Bars
open Pivot (missing closedWord closedEq jump endGap)
open Cable.Octet (Column)
set_option maxRecDepth 4500

variable (n b h : Nat)

def trialPhase (j : Nat) :=
  chosen n b h (mask n b h)+(column n b h).half+(turns n b h-j)*jump n
def lowAt (j : Nat) :=
  (List.range (n+1)).find? fun i => !(atPhaseIndex n b h (trialPhase n b h j) (missing n i))
def search : Nat → Nat
  | 0 => 0
  | k+1 =>
    let r := search k
    if (lowAt n b h r).isNone then k+1 else r
def stop := search n b h (turns n b h)
def selected := (lowAt n b h (stop n b h)).getD n
def alignment := trialPhase n b h (stop n b h)
def signal (w : Bits) := atPhaseIndex n b h (alignment n b h) w

theorem firstPhase (w : Bits) :
    atPhaseIndex n b h (trialPhase n b h 0) w=
      atPhaseIndex n b h (chosen n b h (mask n b h)) w := by
  have u : turns n b h*jump n=(column n b h).half := factorization n b h
  rw [trialPhase,Nat.sub_zero,u,atPhaseIndex,atPhaseIndex,
    Nat.add_assoc (chosen n b h (mask n b h)) (column n b h).half,←Column.interval,
    Nat.add_right_comm,(column n b h).period]

theorem lastPhase : mark n b h (trialPhase n b h (turns n b h))=false := by
  have a := highAt n b h (mask n b h)
  rw [mark,atPhaseIndex] at a
  rw [mark,trialPhase,Nat.sub_self,Nat.zero_mul,Nat.add_zero,atPhaseIndex,
    Nat.add_right_comm,(column n b h).opposite,a]
  rfl

theorem stepPhase (i : Nat) {j : Nat} (l : j<turns n b h) :
    atPhaseIndex n b h (trialPhase n b h j) (missing n i)=
      atPhaseIndex n b h (trialPhase n b h (j+1)) (closedWord n i) := by
  have q : trialPhase n b h j=trialPhase n b h (j+1)+jump n := by
    rw [trialPhase,trialPhase,show turns n b h-j=turns n b h-(j+1)+1 by omega,Nat.succ_mul,
      Nat.add_assoc];omega
  rw [atPhaseIndex,atPhaseIndex,q,endGap]
  exact congrArg (column n b h).value (by omega)

theorem openMark {j : Nat} (l : j<turns n b h) :
    atPhaseIndex n b h (trialPhase n b h j) (missing n n)=
      mark n b h (trialPhase n b h (j+1)) := by
  rw [stepPhase n b h n l,closedEq,if_neg (Nat.lt_irrefl _)];rfl

theorem absent (j : Nat) (a : (lowAt n b h j).isNone=true) (i : Nat) (v : i≤n) :
    atPhaseIndex n b h (trialPhase n b h j) (missing n i)=true := by
  have e := Option.isNone_iff_eq_none.mp a
  have r := List.find?_eq_none.mp e i (List.mem_range.mpr (by omega))
  simpa using r

theorem carries (k : Nat) (l : k≤turns n b h) :
    let j := search n b h k
    let r := trialPhase n b h j
    ((lowAt n b h j).isNone=true → j=k) ∧
    mark n b h r=true ∧ ∀i<n,mask n b (h+1) i=true → pairHigh n b h r i=true := by
  induction k with
  | zero =>
    dsimp only [search]
    refine ⟨fun _ => rfl,?_,?_⟩
    · rw [mark,firstPhase];exact highAt n b h _
    intro i _ g
    rw [pairHigh,firstPhase,firstPhase]
    rw [mask,retained,Bool.and_eq_true] at g
    exact g.2
  | succ k ih =>
    have g := ih (by omega)
    dsimp only [search]
    split
    · rename_i a
      have s : (lowAt n b h k).isNone=true := by rwa [g.1 a] at a
      refine ⟨fun _ => rfl,?_,?_⟩
      · rw [←openMark n b h (by omega)]
        exact absent n b h _ s _ (Nat.le_refl _)
      intro i v _
      have e := absent n b h _ s i (Nat.le_of_lt v)
      rw [stepPhase n b h i (by omega),closedEq,if_pos v] at e
      rw [pairHigh,e,Bool.true_or]
    rename_i a;exact ⟨fun q => False.elim (a q),g.2⟩

theorem high : signal n b h (intact n)=true := (carries n b h _ (Nat.le_refl _)).2.1

theorem retains (i : Nat) (l : i<n) (u : h≤b) (p : mask n b (b+1) i=true) :
    signal n b h (defect n i false)=true ∨ signal n b h (defect n i true)=true :=
  by
    rw [←Bool.or_eq_true]
    exact (carries n b h _ (Nat.le_refl _)).2.2 i l (before n b h (by omega : h<b+1) p)

theorem low : selected n b h≤n ∧ signal n b h (missing n (selected n b h))=false := by
  have g := carries n b h (turns n b h) (Nat.le_refl _)
  have e : (lowAt n b h (stop n b h)).isNone≠true := by
    intro a
    have v : stop n b h=turns n b h := g.1 a
    have u : mark n b h (trialPhase n b h (stop n b h))=true := g.2.1
    rw [v,lastPhase] at u
    cases u
  rw [selected]
  cases u : lowAt n b h (stop n b h) with
  | none => exact False.elim (e (by rw [u];rfl))
  | some i =>
    have a := List.mem_range.mp (List.mem_of_find?_eq_some u)
    have v := List.find?_some u
    exact ⟨Nat.le_of_lt_succ a,by simpa using v⟩

end Rule30.SparseTag.Square.Bars
