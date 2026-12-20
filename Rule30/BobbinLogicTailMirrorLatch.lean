import Rule30.BobbinLogicReel
import Rule30.BobbinLogicTailMirrorPending

/-! A two-valued register. The descendants of the marker itself
write the opposite value. A separate pulse restores the entering
phases so any later cell sees the same instruction. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Latch
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

def cell (b : Bool) : Tape := if b then [1,2,1,2,4] else [4,4,1]
def clock : Tape := [1,0,3]
def next : Tape := [1,3,4]
def rail (b : Bool) : Tape := if b then [3] else []

theorem toggle (b : Bool) : Sends clock (cell b) next (cell (!b)) := by
  cases b <;> exact ⟨rfl,rfl⟩

theorem safe (b : Bool) : Over (Safe 4) (cell b) := by
  cases b <;> unfold Over <;> decide

def eraseIn : Tape := [4,1,3,4,4,4,4,1,3,2,0]
def eraseOut : Tape := [4,1,1,4,4,4,4,1,1,3,1]
def readIn : Bool → Tape
  | false => [4,1,2,3,4,4,4,1,0,0,1]
  | true => [4,1,2,4,0,4,4,3,3,2,2]
def readOut : Bool → Tape
  | false => [4,1,0,3,0,4,4,1,2,1,1]
  | true => [4,1,0,4,0,0,4,3,3,0,3]

theorem erase (b : Bool) : Sends eraseIn (cell b) eraseOut [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem sense (b inv : Bool) : Sends (readIn inv) (cell b) (readOut inv) (rail (b^^inv)) := by
  apply Reel.sound
  cases b <;> cases inv <;> decide +kernel

theorem direct (b : Bool) : Sends (readIn false) (cell b) (readOut false) (rail b) := by
  simpa using sense b false

theorem inverted (b : Bool) : Sends (readIn true) (cell b) (readOut true) (rail (!b)) := by
  simpa using sense b true

/-- A fresh timer sees this phase history once for every active instruction.
One pending layer is consumed, without any restriction on deeper data. -/
theorem pass {w : Tape} (h : Over Release.Race.Pending.low w) :
    Sends clock (w.flatMap Release.higher) clock w := by
  have k : send 0 (w.map Release.Race.Pending.a)=⟨0,w.map Release.Race.Pending.f⟩ := by
    induction w with
    | nil => rfl
    | cons d w ih =>
      have u := ih (fun i e => h i (List.mem_cons_of_mem _ e))
      rcases h d (List.mem_cons_self ..) with rfl|rfl
      · exact congrArg (pre [1]) u
      exact congrArg (pre [0]) u
  exact ((Sends.row (Release.Race.Pending.beginStep _)).thenRun (Sends.row k)).thenRun
    (Sends.row (Release.Race.Pending.pass h).2.2.2)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Latch
