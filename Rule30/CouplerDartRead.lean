import Rule30.CouplerDartQueue
import Rule30.CopperDartBounds

/-! Every source transition is parsed on the uninterrupted orbit.
Both actual ranks determine the NAND decision even on a short circuit. -/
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

theorem physical (k : Nat) (i : Int) :
    (sender n a b).row (strobe n a b k) i=
      run (start n a b) (Dart.time true n a b k) (i+↑(Dart.time true n a b k)) := by
  simp only [Clock.row,sender,scaled,unit,frame,Dart.time,Dart.stride]

theorem loaded (i : Int) :
    (sender n a b).row (epoch n b) i=target (rig n) a b (i+↑(tick n)) := by
  rw [←Fuse.common n a b,physical,launched,start,tick,installed]

theorem headValue :
    (sender n a b).row (epoch n b) ((sender n a b).tap (count n+1))=a := by
  rw [loaded,upper,(pins (rig n) a b).1]

theorem nextValue (e : (rig n).g a=(rig n).g true) :
    (sender n a b).row (epoch n b) ((sender n a b).tap (count n+2))=(!b) := by
  rw [loaded,lower _ _ _ e,(pins (rig n) a b).2]

def control :=
  let c := sender n a b
  let y := c.row (epoch n b)
  active (y (c.tap (count n+1))) (!(y (c.tap (count n+2))))

theorem taps : control n a b ↔ active a b := by
  dsimp only [control]
  rw [headValue]
  cases a
  · simp only [active,Bool.false_and]
  rw [nextValue n true b rfl,Bool.not_not]

theorem advance (i : Nat) (l : live program (input n a b) (i+1)) :
    let c := sender n a b
    let t := strobe n a b i
    let s := current n a b i
    Queue.Binary.State c s t ∧ parse c 18 (c.row t) i s.tape=true ∧
    ∃ k,0<k ∧ (∀d,Move c Flag.shape (c.row t) d ↔ d=k) ∧
      t+k=strobe n a b (i+1) ∧ Queue.Binary.State c (CTS.next s) (t+k) := by
  have z := Queue.Binary.move (table n a b) rfl l
  rw [show (Queue.Fast.raw program).length=18 by decide,
    show Queue.Fast.shape program=Flag.shape by decide] at z
  exact z

theorem parseAt (j : Nat) (l : live program (input n a b) j) :
    let c := sender n a b
    let t := strobe n a b j
    let s := current n a b j
    Queue.Binary.State c s t ∧
      parse c 18 (c.row t) j s.tape=true ∧
      ((∃d,Move c Flag.shape (c.row t) d) ↔ ¬CTS.halted s) := by
  let c := sender n a b
  obtain ⟨f,u,v⟩ := Queue.Binary.reaches (c:=c) rfl l
  have z : Queue.Binary.State c (current n a b j) (strobe n a b j) := ⟨j,f,u,v⟩
  rw [show (Queue.Fast.raw program).length=18 by decide] at v
  have q := (Queue.Binary.transition c (table n a b) z).1
  rw [show Queue.Fast.shape program=Flag.shape by decide] at q
  exact ⟨z,(Queue.Binary.parsed c u v ..).mpr ⟨rfl,rfl⟩,q⟩

theorem joint :
    let c := sender n a b
    let y := c.row (epoch n b)
    parse c 18 y (count n) (payload n a b)=true ∧
    (∃v,parse c 18 y (count n) (a::b::v)=true) ∧
    (Flag.Contains c y ↔ control n a b) ∧
    y (c.tap (count n+1))=a ∧ (a=true → y (c.tap (count n+2))=(!b)) := by
  have h := advance n a b _ (Fuse.lives n a b (count n) (Or.inr (Nat.le_refl _)))
  dsimp only at h ⊢
  rw [Fuse.common] at h
  have y := h.2.1
  rw [Fuse.generated] at y
  obtain ⟨v,g⟩ := Fuse.generatedPair n a b
  refine ⟨y,⟨v,by rw [←g];exact y⟩,(Flag.decoded h.1).2.symm.trans
    ((Fuse.marked _ _ _).trans (taps n a b).symm),headValue n a b,?_⟩
  intro e
  exact nextValue n a b (by rw [e])

theorem actual :
    (Watched.alarm.eventually (start n a b) ↔ control n a b) ∧
      (Failed (run (start n a b)) 0 ↔ control n a b) := by
  rw [taps]
  exact decision (rig n) a b

end Rule30.Coupler.FixedPair
