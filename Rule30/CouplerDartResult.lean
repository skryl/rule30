import Rule30.CouplerDartSimulation
import Rule30.CouplerDartMix

/-! Unedited pairs with single-cell differences on complete physical rows.
The first label is exposed at the common command time, and the second is
exposed at contact. At either site flipping the label while the other is
enabled distinguishes the actual silent and reporting source runs. -/
namespace Rule30.Coupler.FixedPair
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age parse Move)
open Queue.Tower.Sentry.Canal
open Copper
open Copper.Dart (Ray Socket distance lane Ready flight placement sample latency)
open Duo (active negative)
open Ruler (frame)
open Repetition
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Flag (program detected)
open Fuse (input count epoch strobe current payload)
set_option maxRecDepth 4096

variable (n : Nat) (a b : Bool)

def x := encoding.row (input n a b)
def contact := (rig n).contact true
def tested := contact n+delay ((rig n).g true)
def site : Int := 41*↑(rig n).links+29

theorem headOnly (i : Int) :
    run (x n false b) (tick n) i≠run (x n true b) (tick n) i ↔ i=(rig n).upper true := by
  constructor
  · intro e
    by_cases l : i=(rig n).upper true
    · exact l
    exact False.elim (e (singleSite n false b true i l))
  intro e
  rw [x,x,acquired,acquired,e,(pins (rig n) false b).1,(pins (rig n) true b).1]
  decide

theorem tailOnly (i : Int) :
    run (x n a false) (contact n) i≠run (x n a true) (contact n) i ↔ i=westPin (rig n) := by
  rw [x,x,encoded,encoded]
  exact exactLower (rig n) a i

theorem independent (t : Nat) (l : tick n≤t) (h : t≤contact n) (i : Int) :
    (∀a b u,run (x n a b) t i=run (x n u b) t i) ∨
    (∀a b v,run (x n a b) t i=run (x n a v) t i) := by
  unfold contact Dart.Socket.contact at h
  unfold tick at l
  have y := separate (rig n) (t-(rig n).time) (by omega) i
  rw [Nat.add_sub_of_le l] at y
  simp only [x,encoded,start]
  exact y

theorem computed : run (x n a b) (tested n) (site n)=(!(a && b)) := by
  rw [x,encoded]
  exact wire (rig n) a b

theorem ordering :
    tick n≤contact n ∧ contact n<tested n ∧ tested n<emitted n ∧
    emitted n<Dart.time true n a b (count n+1) ∧ emitted n<date n := by
  have q := during n a b
  have v := (rig n).before true
  rw [tested,emitted,date,Dart.Socket.alarm,contact,latency,delay,tick]
  have y : (rig n).time≤(rig n).contact true := Nat.le_add_right _ _
  unfold emitted latency at q
  split at q <;> split <;> omega

theorem signal :
    let c := sender n a b
    let y := c.row (epoch n b)
    let bit := run (x n a b) (tested n) (site n)
    (bit=true ↔ Flag.Contains c y) ∧
    (bit=true ↔ control n a b) ∧
    (bit=true ↔ Halts CTS.next CTS.halted (CTS.initial program (input n a b))) ∧
    (bit=true ↔ Watched.alarm.eventually (x n a b)) ∧
    (bit=true ↔ Failed (run (x n a b)) 0) := by
  have e : run (x n a b) (tested n) (site n)=true ↔ control n a b := by
    rw [computed,taps,active,Bool.not_eq_true']
  have z := exactSignal n a b
  have r := e.trans z.2.2.2.symm
  exact ⟨e.trans (joint n a b).2.2.1.symm,e,r.trans z.2.2.1,
    (r.trans z.2.2.1).trans z.1.symm,r⟩

theorem receiver :
    (active a b →
      First (x n a b) 0 (date n) ∧ Broken (run (x n a b)) 0 (date n+1)) ∧
    (¬active a b → (∀ t, ¬hit (run (x n a b) t) 0) ∧ ¬Failed (run (x n a b)) 0) := by
  rw [x,encoded]
  constructor
  · intro g
    have u := reported (rig n) a b g
    exact ⟨u.1,u.2.2⟩
  intro g
  obtain ⟨rfl,rfl⟩ := negative g
  exact silent (rig n)

theorem contrast :
    Failed (run (x n false true)) 0 ∧ Failed (run (x n true false)) 0 ∧
      ¬Failed (run (x n true true)) 0 := by
  refine ⟨?_,?_,((receiver n true true).2 (by unfold active;decide)).2⟩
  · exact ((receiver n false true).1 (by unfold active;decide)).2.fails
  exact ((receiver n true false).1 (by unfold active;decide)).2.fails

end Rule30.Coupler.FixedPair
