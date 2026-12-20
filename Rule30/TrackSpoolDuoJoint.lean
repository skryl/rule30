import Rule30.TrackSpoolDuoEast
import Rule30.LampStopBankEast

/-! A single initialized row with fixed exteriors. Two copies of
the input drive two different devices. The eastern patch exposes
the first two complete command images. The western register fires
on a halt in the first three controller states. It does not read
or consume the output of the eastern patch. -/
namespace Rule30.TrackSpool.Duo.Joint
open DoubleRelay.Bobbin Track
open LampStop
open HiddenTile.Register (detector)
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {α : Type} (a : Alphabet α) (c : Controller α)

def anchor (n : Nat) :=
  let j := Bank.seam n+↑(extent a c (n+1))
  j+(-j)%5

def row (w : List α) : Row := fun i =>
  if i<Bank.seam w.length then Bank.code c w i else
  board a c (anchor a c w.length) (frame w) i

def tape (w : List α) := observed a c (row a c w) (anchor a c w.length) (w.length+1)

theorem count (w : List α) : (frame w).length=w.length+1 := by
  cases w <;> simp [frame,Track.mark]

theorem west (w : List α) : ∀i<Bank.seam w.length,row a c w i=Bank.code c w i := by
  intro i l
  rw [row,if_pos l]

theorem east (w : List α) :
    Installed a c (row a c w) (anchor a c w.length) (frame w) := by
  intro i h
  rw [row,if_neg]
  rw [count] at h
  unfold anchor at h
  dsimp only at h
  omega

theorem exterior (w : List α) :
    (∃j,HiddenTile.Restart.Past (row a c w) j) ∧
    ∀i,anchor a c w.length<i → row a c w i=Pulse.base 0 i := by
  have g := (Bank.fixed Bank.zero (Bank.both c w) (Bank.testHead c w)).1
  unfold HiddenTile.Restart.Past at g
  constructor
  · refine ⟨min (Bank.seam w.length) (Grid.Revisit.PhaseCounter.Wheel.limit
      (Bank.time (Bank.both c w).length) (Bank.width (Bank.both c w).length)),?_⟩
    intro i h
    exact (west a c w i (by omega)).trans
      (g i (by omega))
  intro i h
  rw [(east a c w).front i h,Pulse.base,Pulse.base]
  apply decide_eq_decide.mpr
  unfold anchor
  dsimp only
  omega

variable (ne : ∀x b,c.kind x≠.halt → c.output b x≠[]) {w : List α}
include ne

theorem alarm (e : Ready c w) (f : Bank.Continues c w) (t : Nat) :
    detector.fires (run (row a c w) t) ↔ t=Bank.date (2*w.length) ∧ Bank.Halt2 c w :=
  Bank.openDetector c ne a e f (west a c w) t

theorem both (safe : Weave.Counter.Safe c w) (l : Track.kind c w≠.halt) :
    let P := a.program c
    let u := a.input c w
    let v := tape a c w
    let k := cost P u
    let d := cost P (v 1)
    v 0=u ∧
    iterateSource CTS.next (Switch.source P u) k=Switch.source P (v 1) ∧
    iterateSource CTS.next (Switch.source P u) (k+d)=Switch.source P (v 2) ∧
    (∀t,detector.fires (run (row a c w) t) ↔ t=Bank.date (2*w.length) ∧ Bank.Halt2 c w) := by
  have h : w≠[] := by intro r;subst w;exact l rfl
  have e : Ready c w := safe 0 h
  have f : Bank.Continues c w := fun l' =>
    readyNext a c ne (Track.initial h) e l' safe
  have j : tape a c w=shown a c (anchor a c w.length) (frame w) := by
    funext i
    rw [tape,←count w]
    exact (east a c w).start e i
  dsimp only
  rw [j]
  obtain ⟨d,b,k⟩ := startup a c ne (anchor a c w.length) safe l
  exact ⟨d,b,k,alarm a c ne e f⟩

end Rule30.TrackSpool.Duo.Joint
