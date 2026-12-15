import Rule30.CompassBellCrestGridSeriesRegular

/-!
Index-by-index commands, including every failed test. The source
head, a single physical cell and the next alarm agree on the
conjunction of the independent mask bit and the threshold test.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Series
open Pulse (Word)

theorem leadOn (w : Word) (l : lead w<w.length) : w[lead w]?=some true := by
  induction w with
  | nil => rw [lead,List.length_nil] at l;omega
  | cons b w ih =>
    cases b
    · rw [lead,List.length_cons] at l
      rw [lead,List.getElem?_cons_succ,ih (by omega)]
    rfl

theorem picked {k : Nat} (w : Word) (e : w[k]?=some true) : lead w≤k := by
  induction w generalizing k with
  | nil => simp at e
  | cons b w ih =>
    cases b
    · rw [lead]
      cases k with
      | zero => simp at e
      | succ k =>
        rw [List.getElem?_cons_succ] at e
        have := ih e;omega
    rw [lead];omega

theorem commands {i j : Nat} (h : Nat) (l : i<j) : command h i<command h j := by
  rw [synchronized,synchronized]
  have := later h l;omega

namespace Bank
variable (a : Bank) {k : Nat}

def qualifies (k : Nat) := k<a.n ∧ a.mask[k]?=some true
instance (k : Nat) : Decidable (a.qualifies k) := by unfold qualifies;infer_instance

theorem selected (p : a.hit) : a.qualifies a.index := by
  have u := a.bound
  have v := a.shape
  exact ⟨p,leadOn _ (by change a.index<_;unfold hit at p;omega)⟩

theorem earliest (p : a.qualifies k) : a.index≤k ∧ a.hit :=
  ⟨picked _ p.2,Nat.lt_of_le_of_lt (picked _ p.2) p.1⟩

theorem acceptsAny : accepts a.seed ↔ ∃ k,a.qualifies k :=
  a.verdict.trans ⟨fun e => ⟨_,a.selected e⟩,fun ⟨_,p⟩ => (a.earliest p).2⟩

theorem checked (e : Before a.seed (command a.h k)) :
    target.marked (a.atStep (command a.h k)) ↔ a.qualifies k := by
  have eq (p : a.hit) : k≤a.index :=
    Nat.le_of_not_gt (fun t => e _ (commands _ t) (a.first p).2)
  constructor
  · intro m
    have z : a.hit := Classical.byContradiction (fun p => a.quiet p _ m)
    have g : a.index≤k := Nat.le_of_not_gt (fun t => a.live _ (commands _ t) m)
    rw [Nat.le_antisymm (eq z) g];exact a.selected z
  intro p
  obtain ⟨g,z⟩ := a.earliest p
  rw [Nat.le_antisymm (eq z) g];exact (a.first z).2

theorem monitors (e : Before a.seed (command a.h k)) :
    (a.atStep (command a.h k)).phase=target.mark := by
  apply Fin.ext
  rw [a.phaseAt e,synchronized]
  change (15+129*port a.h k)%36=15
  unfold port;omega

theorem decision (e : Before a.seed (command a.h k)) :
    (a.atStep (command a.h k)).tape.head?=some (decide (a.qualifies k)) := by
  have q := a.monitors e
  by_cases p : a.qualifies k
  · rw [decide_eq_true p];exact ((a.checked e).mpr p).2
  have g := a.active e
  have z : (a.atStep (command a.h k)).tape.head?≠some true :=
    fun f => p ((a.checked e).mp ⟨q,f⟩)
  rw [decide_eq_false p]
  generalize (a.atStep (command a.h k)).tape=u at *
  rcases u with _|⟨(_|_),_⟩ <;> simp_all

end Bank
end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Series

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series
open Bell.Crest.Scan.Split.Grid.Series (Bank suffix)

abbrev visit := Bell.Crest.Scan.Split.Grid.Series.command

theorem probe {a : Bank} {k : Nat} (p : ready a (visit a.h k)) :
    gate a (visit a.h k) 2=decide (a.qualifies k) ∧
      (Watched.alarm.fires (sample a (visit a.h k)) ↔ a.qualifies k) := by
  have q := carries p (a.monitors p)
  exact ⟨Option.some.inj (q.symm.trans (a.decision p)),(immediate p).trans (a.checked p)⟩

theorem unbounded (n : Nat) : ∃ h,n≤lastSlot h ∧
    ¬Watched.alarm.eventually (code.row (suffix h (lastSlot h)).seed) ∧
    ∀ i<n,code.row (suffix h i).seed=flip (code.row (suffix h (i+1)).seed) (sensor h i) ∧
      Watched.Control.First (code.row (suffix h i).seed) (13*visit h i+11) := by
  have q : n≤lastSlot n := by
    have : n<2^n := Nat.lt_two_pow_self
    unfold lastSlot Bell.Crest.Scan.Split.Grid.Series.top;omega
  refine ⟨n,q,noneChosen n,?_⟩
  intro i l
  exact ⟨by rw [installed,installed];exact earlier (by omega),chosen (by omega)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series
