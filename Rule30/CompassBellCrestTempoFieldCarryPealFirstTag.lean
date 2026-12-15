import Rule30.CompassBellCrestTempoFieldCarryPealBreak

/-! The same differing operand is a marked one on its first live
reply. There were no marks before it, including in the two
preparatory passes. The following report is the first. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Peal
open Pulse (Word)
open Recur


open Chime (target go)
open Recur.Tag (reports)

def entry (w : Word) := Chime.start (deck w)
def marked (w : Word) (i : Nat) := target.marked (go (entry w) i)
def command (w : Word) (n : Nat) := Chime.date (deck w) (atTurn n)+1
def initialMark (w : Word) (i : Nat) := marked w i ∧ ∀j<i,¬marked w j
def report (x : Row) (t : Nat) := reports x t ∧ ∀u<t,¬reports x u

variable {w : Word} {n k i : Nat}

theorem Start.index (h : Start w n) : atTurn n<(deck w).length := by
  have := h.bound
  rw [size]
  unfold atTurn
  omega

theorem Start.selector (h : Start w n) (i : Nat) (l : i≤atTurn n) :
    Chime.current (deck w) i=Chime.current [] i := by
  unfold Chime.current
  induction i with
  | zero => rfl
  | succ i ih => rw [Recur.state,Recur.state,ih (by omega),h.before _ (by omega)]

theorem Start.high (h : Start w n) :
    Chime.current (deck w) (atTurn n)=true ∧ Chime.menu (deck w) (atTurn n)=true := by
  rw [h.selector _ (by omega),Chime.value _ _ (by simp),List.length_nil,Nat.sub_zero,
    if_pos (by unfold atTurn;omega),bit,h.1]
  exact ⟨rfl,rfl⟩

theorem Start.raw (h : Start w n) :
    reply (seed w) (atTurn n)=contact n ∧ run (seed w) (contact n) (-1066)=true := by
  obtain ⟨g,q⟩ := Chime.loaded (deck w)
  have a := h.high
  unfold Chime.current at a
  have f : reply (seed w) (atTurn n)=contact n := by
    rw [seed,reply,(g.live _).2,q,a.1,(timing n).2.2.1]
    rfl
  refine ⟨f,?_⟩
  rw [←f]
  change mark (Chime.seed (deck w)) _=_
  rw [Chime.sample,Chime.atOne,Bool.and_eq_true]
  exact h.high

theorem Start.firstHigh (h : Start w n) :
    mark (seed w) (atTurn n)=true ∧ ∀i<atTurn n,mark (seed w) i≠true := by
  constructor
  · rw [mark,h.raw.1,h.raw.2]
  intro i l
  rw [ne_eq,seed,Chime.sample,Chime.atOne,h.selector _ (by omega),h.before _ l,
    ←Chime.atOne,←Chime.sample]
  exact fun g => Bool.false_ne_true ((Chime.rawTests [] i (by simp)).mp g).1

theorem ordered (w : Word) (h : k≤i) : Chime.date w k≤Chime.date w i := by
  induction i with
  | zero => rw [show k=0 by omega];omega
  | succ i ih =>
    by_cases g : k≤i
    · exact Nat.le_trans (ih g) (by have := Chime.grows w i;omega)
    rw [show k=i+1 by omega];omega

theorem Start.source (h : Start w n) : initialMark w (command w n) := by
  constructor
  · exact (Chime.sample _ _).mp h.firstHigh.1
  intro i l g
  obtain ⟨k,rfl⟩ := Chime.active _ _ g
  have q : k<atTurn n := by
    apply Nat.lt_of_not_ge
    intro e
    have := ordered (deck w) e
    unfold command at l
    omega
  exact h.firstHigh.2 k q ((Chime.sample _ _).mpr g)

theorem Start.firstReport (h : Start w n) : report (seed w) (alert n) := by
  rw [report,seed,Chime.completes]
  refine ⟨⟨atTurn n,(timing n).2.2.2,h.firstHigh.1⟩,?_⟩
  intro u l g
  obtain ⟨i,rfl,q⟩ := (Chime.completes _ _).mp g
  rw [(timing n).2.2.2] at l
  exact h.firstHigh.2 i (by unfold Chime.finish period at *;omega) q

theorem silent (t : Nat) : ¬reports quiet t := by
  rw [quiet,Chime.completes]
  rintro ⟨i,_,g⟩
  exact Bool.false_ne_true ((Chime.rawTests [] i (by simp)).mp g).1

theorem halts (w : Word) :
    Halts CTS.next target.marked (entry w) ↔ ∃n,Start w n := by
  rw [entry,←Chime.detects,←seed]
  constructor
  · rintro ⟨t,q⟩
    apply Classical.byContradiction
    intro e
    rw [constant e] at q
    exact silent _ q
  rintro ⟨n,h⟩
  exact ⟨_,h.firstReport.1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Peal
