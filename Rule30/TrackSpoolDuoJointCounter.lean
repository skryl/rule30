import Rule30.TrackSpoolDuoJoint
import Rule30.TrackSpoolDuoExample

/-! Exact scope of the joint physical alarm on compiled counters.
A zero branch directly into halt is visible in this window. A taken
nonzero branch still has to perform the digit scan, even when the
destination of the instruction will halt. -/
namespace Rule30.TrackSpool.Duo.Joint
open DoubleRelay.Bobbin Weave Counter
open HiddenTile.Register (detector)
open LampStop
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {n : Nat} (p : Program (Fin n)) (s : Two.Config (Fin n))

def counter := row (Small.symbols n) (Small.machine p) (Small.input s)
def display := tape (Small.symbols n) (Small.machine p) (Small.input s)
def date := Bank.date (2*(Small.input s).length)

variable (live : ¬Two.stopped p s)
include live

theorem halt2 : Bank.Halt2 (Small.machine p) (Small.input s) ↔
    jump (order p s.pc) s=true ∧ Two.stopped p (Two.step p s) := by
  rw [Bank.Halt2,Machine.first _ _ live,Machine.second _ _ live]
  simp only [reduceCtorEq,false_or]
  rw [Small.shape,Small.step,Machine.checkedFrame p s live]
  cases h : jump (order p s.pc) s
  · rw [(enter p s _ (room s _ (fits_compact s)) h).step,
      pack,Index.kind_array _ _ _ (positive _)]
    change Track.Kind.prefix=.halt ↔ false=true ∧ _
    simp
  rw [(zeroExit p s _ (room s _ (fits_compact s)) h).step,execute_eq _ _ live,
    Counter.encode,pack,Index.kind_array _ _ _ (positive _)]
  change (if stopping p (Two.step p s).pc then Track.Kind.halt else .localStep)=.halt ↔
    true=true ∧ _
  simp [halting]

theorem together :
    let P := Track.Binary.payload p
    let u := Track.Binary.word p s
    let y := CTS.initial (Track.Binary.source p) (Track.Binary.input p s)
    let k := cost P u
    let d := cost P (display p s 1)
    display p s 0=u ∧
    iterateSource CTS.next y k=Switch.source P (display p s 1) ∧
    iterateSource CTS.next y (k+d)=Switch.source P (display p s 2) ∧
    (∀t,detector.fires (run (counter p s) t) ↔
      t=date s ∧ jump (order p s.pc) s=true ∧ Two.stopped p (Two.step p s)) := by
  obtain ⟨a,b,c,h⟩ := both (Small.symbols n) _ (Small.nonempty p) (Small.correct p s).1
    (by rw [Machine.first p s live];decide)
  refine ⟨a,b,c,fun t => ?_⟩
  rw [counter,h,halt2 p s live]
  rfl

omit live in
theorem separates (x y t : Nat) :
    let p := Example.program
    let s := Example.start x y
    detector.fires (run (counter p s) t) ↔
      t=date s ∧ Halts (Two.step p) (Two.stopped p) s := by
  intro q r
  rw [(together q r (Example.live x y)).2.2.2 t,Example.source]
  change _ ∧ (true && decide (x=0))=true ∧ _ ↔ _
  simp only [Bool.true_and,decide_eq_true_eq]
  exact and_congr_right' (by
    constructor
    · exact fun a => a.1
    intro h
    subst x
    exact ⟨rfl,rfl⟩)

end Rule30.TrackSpool.Duo.Joint
