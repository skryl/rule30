import Rule30.CompassBellApertureSevenSoundFrameFlip

/-! On all prefixes the all-tick detector is the literal pair 00.
No calendar or strobe is an input to the detector. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Frame
open Rotor.Front.Pair.Compass.Queue
open SparseTag

variable (xs : Bits) (n : Nat) {b : Bool} {i : Nat}

private theorem late (u t m : Nat) (h : u<t) : u<Shell.date t m+98 := by
  unfold Shell.date;omega

private theorem readyInPeriod :
    let q := Extended.pair xs n
    let k := Tide.index xs.length n
    ∃t,6929*q.start true k≤t ∧ t<6929*q.start true (k+1) ∧
      Two.alarm.fires (run (physical xs n true) t) := by
  intro q k
  have e := inside xs n 0 (Nat.zero_le _)
  dsimp only at e
  rw [Nat.mul_zero,Nat.add_zero] at e
  refine ⟨first xs n+98,?_,e.2.2,?_⟩
  · rw [e.1];exact Nat.le_trans (Nat.le_of_lt e.2.1) (Nat.le_add_right _ _)
  exact (Two.direct (entered xs n true)).now

private theorem fired (h : (Extended.pair xs n).Live b i) :
    let q := Extended.pair xs n
    Mark (q.tape b i) → ∃t,6929*q.start b i≤t ∧ t<6929*q.start b (i+1) ∧
      Two.alarm.fires (run (physical xs n b) t) := by
  intro q
  intro g
  obtain ⟨rfl,e⟩ := q.last h g
  have z : q.index=Tide.index xs.length n := rfl
  rw [e,z]
  exact readyInPeriod xs n

private theorem signalled (h : (Extended.pair xs n).Live b i) :
    let q := Extended.pair xs n
    (∃t,6929*q.start b i≤t ∧ t<6929*q.start b (i+1) ∧
      Two.alarm.fires (run (physical xs n b) t)) → Mark (q.tape b i) := by
  intro q
  rintro ⟨t,_,l,g⟩
  cases b
  · exact False.elim (Bool.false_ne_true ((Two.output (entered xs n false)).1.mp ⟨t,g⟩))
  apply Classical.byContradiction
  intro e
  have a := Nat.lt_of_lt_of_le l (Nat.mul_le_mul_left 6929 (q.bound (q.nextLive h e)))
  change t<6929*(Extended.pair xs n).time at a
  rw [←mark] at a
  exact (Two.direct (entered xs n true)).earlier t (late _ _ _ a) g

theorem during (h : (Extended.pair xs n).Live b i) :
    let q := Extended.pair xs n
    Mark (q.tape b i) ↔ ∃t,6929*q.start b i≤t ∧ t<6929*q.start b (i+1) ∧
      Two.alarm.fires (run (physical xs n b) t) :=
  ⟨fired xs n h,signalled xs n h⟩


theorem command (h : (Extended.pair xs n).Live b i) :
    let q := Extended.pair xs n
    let c := clock xs n b
    c.RawReport (Fast.shape Extended.prog) 3 i 0 ↔
      ∃t,6929*q.start b i≤t ∧ t<6929*q.start b (i+1) ∧ Two.alarm.fires (run (physical xs n b) t) :=
  (reports xs n b h).trans (during xs n h)

def scene (xs : Bits) (n : Nat) (b : Bool) (i : Nat) :=
  run (physical xs n b) (6929*(Extended.pair xs n).start b i)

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
      refine ⟨t-6929*(Extended.pair xs n).start b i,?_⟩
      rw [scene,←run_add,Nat.add_sub_of_le l]
      exact a
  advance := by
    intro s x r g
    cases r with
    | read xs n b i h =>
      let q := Extended.pair xs n
      have p := Nat.mul_lt_mul_of_pos_left (q.rises h) (show 0<6929 by decide)
      have z := q.nextLive h g
      refine ⟨6929*q.start b (i+1)-6929*q.start b i,by omega,?_,?_⟩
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

private theorem beginAt (x : Row) (q : Envelope.Pair) : run x (6929*q.start b 0)=x := by
  rw [zero,Nat.mul_zero];rfl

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

end Rule30.Watched.Control.Seven.Edge.Sound.Frame
