import Rule30.BobbinLogicTailResonanceFeedback
import Rule30.BobbinLogicReturnSubstRampFire

/-! An ordinary binary slot selects a delay of zero or three sweeps.
The delay steers the same readout packets, the pulse generator erases,
and the selected word is the entire next high-position queue. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Launch
open Drift (Sends)
open HiddenTile.Ivy.Fifo (Word line)
open Subst
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1300000

def cut (b : Bool) := if b then [3] else ([] : Tape)
def delay (b : Bool) := 3*Ramp.label b+8
def pulses (b : Bool) := Ramp.active (Ramp.label b)
def route (b : Bool) := (pulses b).tail++[0]
def schedule : Tape :=
  [1,2,3,2,1,3,2,2,3,3,2,3,0,0,3,1,1,1,3,2,0,3,0,1,2,3,0,2,2,2,3]
def trigger := Drift.single schedule++Drift.shifts 4

theorem timing (b : Bool) :
    Sends (pulses b) (cut b++trigger) (route b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem branch (b : Bool) (f : Bool → Tape) :
    turns ⟨4,Ramp.block f++cut b++trigger⟩ (delay b)=⟨0,f b⟩ := by
  have e := (Ramp.fire (b:=b) (k:=Ramp.label b) (by cases b <;> rfl) f).join (timing b)
  change Sends (pulses b) _ _ _ at e
  rw [List.append_assoc]
  have r := Fifo.Scale.closes (p:=4) (q:=0) (i:=pulses b)
    (a:=Ramp.block f++(cut b++trigger)) (by rw [e.1];cases b <;> rfl)
  rw [e.2,List.append_nil,show (pulses b).length=delay b from Ramp.span _] at r
  exact r

def left (f : Bool → Tape) := Energy.literal 0 (Ramp.block f)++[false,false,false]
def right := false::Energy.literal 4 trigger
def input (f : Bool → Tape) (b : Bool) := left f++b::right

theorem installed (f : Bool → Tape) (b : Bool) :
    scan 0 (input f b)=⟨4,Ramp.block f++cut b++trigger⟩ := by
  have e : scan 0 [false,false,false,b,false]=⟨0,cut b⟩ := by cases b <;> rfl
  have a : input f b=Energy.literal 0 (Ramp.block f)++
      ([false,false,false,b,false]++Energy.literal 4 trigger) := by
    rw [input,left,List.append_assoc]
    rfl
  rw [a,scan.append,Energy.install]
  change pre _ (scan 0 (_++_))=_
  rw [scan.append,e]
  change pre _ (pre _ (scan 0 (Energy.literal 4 _)))=_
  rw [Energy.install,List.append_assoc]
  rfl

theorem readout (f : Bool → Tape) (b : Bool) :
    read (input f b) (stamp (input f b) (delay b))=⟨0,f b⟩ := by
  rw [Fifo.exact,installed,branch]

theorem continuing (f : Bool → Tape) (b : Bool) (j : Nat) :
    read (input f b) (stamp (input f b) (delay b+j))=turns ⟨0,f b⟩ j := by
  rw [Fifo.exact,turns.add,installed,branch]

theorem halt (f : Bool → Tape) (b : Bool) :
    (∃t,line source (input f b) t=[]) ↔ drains ⟨0,f b⟩ := by
  rw [Fifo.halt,installed,Depth.drop _ (delay b),branch]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Launch
