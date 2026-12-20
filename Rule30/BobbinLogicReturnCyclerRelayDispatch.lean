import Rule30.BobbinLogicReturnCyclerRelayArray

/-! Protect the later registers from the very first sweep, with
one ordinary high per unit. Neither branch includes a copy of a
register. Both the selection and the release happen on the source. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice
open Drift (Sends)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxRecDepth 18000

def quiet (k : Nat) := still (6*k+6)
def fromPhase (k : Nat) (first : Bool) := if first then reply k else quiet k

theorem fromSize (k : Nat) (first : Bool) :
    (fromPhase k first).length=6*k+6 := by
  cases first
  · exact sizeStill _
  · exact (size k).2.1

def prepare (k : Nat) (first : Bool) : ArrayCode → Tape
  | .last f => Drift.convert (fromPhase k first) (clock k) (terminal first f)
  | .more f n a =>
    Drift.convert (fromPhase k first) (quiet k) (gap first f++left) ++
    Reel.ticks 0 n ++ Drift.convert (quiet k) (quiet k) right ++ prepare k false a

theorem load (k : Nat) (first : Bool) (a : ArrayCode) :
    Sends (fromPhase k first) (prepare k first a) (clock k) (program first a) := by
  induction a generalizing first with
  | last f =>
    exact Drift.realizes _ _ _ ((fromSize k first).trans (size k).2.2.symm)
  | more f n a ih =>
    have x := Drift.realizes (fromPhase k first) (quiet k) (gap first f++left)
      ((fromSize k first).trans (sizeStill _).symm)
    have y := Drift.realizes (quiet k) (quiet k) right rfl
    have g := (((x.join (stays (6*k+6) n)).join y).join (ih false))
    simpa only [program,hold,prepare,List.append_assoc] using g

def layout (k n : Nat) (a : ArrayCode) := data true n++prepare k true a
def tape (k n : Nat) (a : ArrayCode) := Energy.literal 0 (layout k n a)
def time (k : Nat) := 6*k+41
def Hits (k n : Nat) (b : Bool) := (n+k)%5=label b

theorem computed (k n : Nat) (a : ArrayCode) :
    turns ⟨0,layout k n a⟩ (6*k+6)=⟨4,fields true (n+k)++program true a⟩ := by
  have h := ((run true k n).thenRun (transfer true (n+k))).join (load k true a)
  change Sends (request k) _ _ _ at h
  have g := Scale.closes (p:=0) (q:=4) (i:=request k) (a:=data true n++prepare k true a)
    (by rw [h.1,fit])
  rw [(size k).1,h.2] at g
  exact g

variable {k n : Nat} {b : Bool}

theorem selected (h : Hits k n b) (a : ArrayCode) :
    turns ⟨0,layout k n a⟩ (time k)=target b a := by
  rw [show time k=6*k+6+35 from rfl,turns.add,computed]
  exact dispatch h a

theorem binary (h : Hits k n b) (a : ArrayCode) :
    let w := tape k n a
    Fifo.read w (stamp w (time k))=target b a := by
  dsimp only
  rw [Fifo.exact,tape,Energy.install]
  exact selected h a

theorem halts (h : Hits k n b) (a : ArrayCode) :
    (∃t,line source (tape k n a) t=[]) ↔ drains (target b a) := by
  rw [Fifo.halt,tape,Energy.install,Depth.drop _ (time k),selected h]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice
