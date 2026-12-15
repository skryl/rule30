import Rule30.CompassBellApertureSevenSoundOverlap

/-! On all prefixes the all-tick detector is the literal pair 00.
No calendar or strobe is an input to the detector. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Later
open Rotor.Front.Pair.Compass.Queue
open SparseTag

variable (xs : Bits) (n : Nat) {b : Bool} {i : Nat}

theorem during (h : (Extended.pair xs n).Live b i) :
    let q := Extended.pair xs n
    Mark (q.tape b i) ↔ ∃t,q.start b i≤t ∧ t<q.start b (i+1) ∧
      Two.alarm.fires (run (physical xs n b) t) := by
  let q := Extended.pair xs n
  constructor
  · intro g
    obtain ⟨rfl,e⟩ := q.last h g
    rw [e]
    obtain ⟨l,v,m⟩ := inside xs n 0 (Nat.zero_le _)
    have a := Two.direct (entered xs n true)
    exact ⟨_,Nat.le_trans (Nat.le_of_lt (Nat.lt_trans l v)) (Nat.le_add_right _ _),m,a.now⟩
  rintro ⟨t,_,l,g⟩
  cases b
  · exact False.elim (Bool.false_ne_true ((Two.output (entered xs n false)).1.mp ⟨t,g⟩))
  apply Classical.byContradiction
  intro e
  have a := Nat.lt_trans (Nat.lt_of_lt_of_le l (q.bound (q.nextLive h e))) (time xs n).1
  exact (Two.direct (entered xs n true)).earlier t (by unfold Shell.date;omega) g

theorem command (h : (Extended.pair xs n).Live b i) :
    let q := Extended.pair xs n
    let c := clock xs n b
    c.RawReport (Fast.shape Extended.prog) 3 i 0 ↔
      ∃t,q.start b i≤t ∧ t<q.start b (i+1) ∧ Two.alarm.fires (run (physical xs n b) t) :=
  (reports xs n b h).trans (during xs n h)

def scene (xs : Bits) (n : Nat) (b : Bool) (i : Nat) :=
  run (physical xs n b) ((Extended.pair xs n).start b i)

inductive Rel : CTS.Config SparseTag.program → Row → Prop where
  | read (xs : Bits) (n : Nat) (b : Bool) (i : Nat) (h : (Extended.pair xs n).Live b i) :
      Rel ((Extended.pair xs n).tape b i) (scene xs n b i)

def sim : Simulation (@CTS.next SparseTag.program) SparseTag.target.marked Two.alarm where
  Rel := Rel
  finish := by
    intro s x r g
    cases r with
    | read xs n b i h =>
      obtain ⟨t,l,_,a⟩ := (during xs n h).mp g
      refine ⟨t-(Extended.pair xs n).start b i,?_⟩
      rw [scene,←run_add,Nat.add_sub_of_le l]
      exact a
  advance := by
    intro s x r g
    cases r with
    | read xs n b i h =>
      let q := Extended.pair xs n
      have p := q.rises h
      have z := q.nextLive h g
      refine ⟨q.start b (i+1)-q.start b i,by omega,?_,?_⟩
      · have e : CTS.next (q.tape b i)=q.tape b (i+1) := (Flare.Focus.Path.successor ..).symm
        rw [e,scene,←run_add,Nat.add_sub_of_le (Nat.le_of_lt p)]
        exact .read _ _ _ _ z
      intro j l f
      rw [scene,←run_add] at f
      unfold q at l p
      exact g ((during xs n h).mpr ⟨_,Nat.le_add_right _ _,by omega,f⟩)

variable (b : Bool)

private theorem zero (q : Envelope.Pair) : q.start b 0=0 := by
  simp [Envelope.Pair.start,Envelope.stamp,Flare.Focus.Path.elapsed,
    Flare.Focus.Path.state,iterateSource,CTS.initial]

private theorem beginAt (x : Row) (q : Envelope.Pair) : run x (q.start b 0)=x := by
  rw [zero];rfl

theorem init :
    sim.Rel (CTS.initial SparseTag.program (Tide.raw xs n b)) (code.row (Tide.raw xs n b)) := by
  have e : scene xs n b 0=physical xs n b := beginAt b (physical xs n b) (Extended.pair xs n)
  rw [encoded,←e]
  exact Rel.read xs n b 0 (fun _ => Nat.zero_le _)

theorem correct :
    Two.alarm.eventually (code.row (Tide.raw xs n b)) ↔
      Reaches (CTS.initial SparseTag.program (Tide.raw xs n b)) :=
  (sim.correct (init xs n b)).symm

theorem inseparable {L : Bits → Prop} (d : Nat) (hd : 0<d)
    (h : ∀n,d∣n+1 → ∀b,L (Tide.raw xs n b) ↔ Two.alarm.eventually (code.row (Tide.raw xs n b))) :
    ¬Rotor.Front.Pair.Compass.Ring.Peak.Color.regular L :=
  Tide.nonregular xs d hd (fun n l b => (h n l b).trans ((correct xs n b).trans (Tide.source xs n b)))

end Rule30.Watched.Control.Seven.Edge.Sound.Later
