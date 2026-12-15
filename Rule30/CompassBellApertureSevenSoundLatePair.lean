import Rule30.CompassBellApertureSevenSoundUrgent

/-! Any pair with the stated source certificates can be compiled.
This supplies both the positive candidate and its first-command
number. Discovering those for arbitrary histories remains open. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Envelope.Late
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry

variable (q : Late)

theorem paired (b : Bool) :
    let p := q.compile
    let x := p.code.row (q.raw b)
    let c := p.clock b
    x=c.x ∧ p.sim.Rel (CTS.initial q.plan.prog (q.raw b)) x ∧
    c.Loaded (extend q.plan) ∧
    (alarmBit.eventually x ↔ Halts CTS.next q.plan.marked (CTS.initial q.plan.prog (q.raw b))) ∧
    (∀i,(b=true → i≤q.index) →
      (c.RawReport (Fast.shape (extend q.plan)) q.plan.mark.val i 0 ↔
        ∃t,p.start b i≤t ∧ t<p.start b (i+1) ∧ alarmBit.fires (run x t))) := by
  let p := q.compile
  refine ⟨p.encoded b,?_,p.loaded b,p.report b,?_⟩
  · change p.sim.Rel _ (p.code.row (p.raw b))
    rw [p.encoded]
    exact p.init b
  intro i h
  have e : p.code.row (q.raw b)=(p.clock b).x := p.encoded b
  rw [e]
  exact p.command h

theorem timed :
    let p := q.compile
    let c := p.clock true
    let i := q.index
    let T := p.start true i
    let x := p.code.row (q.raw true)
    c.RawReport (Fast.shape (extend q.plan)) q.plan.mark.val i 0 ∧
    (∀k<i,¬c.RawReport (Fast.shape (extend q.plan)) q.plan.mark.val k 0) ∧
    c.Mark q.plan.prog.size q.plan.mark.val (c.row p.age) ∧
    ¬c.Mark q.plan.prog.size q.plan.mark.val (Canal.Fork.viewed c (3*i+1) T 0) ∧
    ∀j≤T,T<Shell.date T j ∧ Shell.date T j<p.start true (i+1) ∧
      Break (view x j) (Shell.date T j) ∧ Landing.InPhase (view (p.edit true) j) T := by
  let p := q.compile
  have a : p.start true q.index=p.time := p.markedTime
  have g := p.first
  refine ⟨g.1,g.2.1,g.2.2.2,?_,?_⟩
  · rw [a];exact p.erased
  intro j h
  rw [a] at h ⊢
  have z := p.timer j h
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_of_eq a.symm) z.1,z.2.1,z.2.2,p.protectedAll j⟩

theorem quiet :
    let p := q.compile
    let c := p.clock false
    (∀i,¬c.RawReport (Fast.shape (extend q.plan)) q.plan.mark.val i 0) ∧
    (∀j,Rings (view c.x j)) ∧ (∀j,alarmBit.eventually (view (p.edit false) j)) := by
  let p := q.compile
  refine ⟨fun i h => (q.sustained (i+1) i (by omega)).2
    ((p.reports false (i:=i) (fun e => by contradiction)).mp h),
    fun j => Shell.silent (Shell.across (p.entered false) j),?_⟩
  exact fun j => (p.reversal false j).mpr rfl

end Rule30.Watched.Control.Seven.Edge.Sound.Envelope.Late

namespace Rule30.Watched.Control.Seven.Edge.Sound.Extended
open SparseTag

theorem exceeds (xs : Bits) (n : Nat) :
    Tide.index xs.length n≤128*Tide.time xs n := by
  let q := pair xs n
  have a (i : Nat) (h : i≤q.index) : i≤q.start true i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      exact Nat.lt_of_le_of_lt (ih (by omega)) (q.rises (fun _ => by omega))
  have u := a q.index (Nat.le_refl _)
  rw [q.markedTime,sameTime] at u
  exact u

theorem unbounded (d : Nat) :
    let n := Tide.levels d
    let q := pair [] n
    let k := Tide.index 0 n
    let x := code.row (Tide.raw [] n true)
    Depth.rounds n=d ∧ d<k ∧
    ∀j≤k,∃u,q.start true k<u ∧ u<q.start true (k+1) ∧ Break (view x j) u := by
  have e := Tide.dateEq [] d d (Nat.le_refl _)
  rw [show Tide.extend [] d d=[] by simp [Tide.extend]] at e
  refine ⟨Tide.depthCount d,?_,?_⟩
  · rw [show ([] : Bits).length=0 from rfl] at e
    rw [e,Tide.date]
    omega
  intro j l
  exact ⟨_,inside [] (Tide.levels d) j (Nat.le_trans l (exceeds [] (Tide.levels d)))⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Extended
