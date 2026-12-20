import Rule30.BobbinLogicTailResonanceBranch

/-! An arbitrary word may be installed between two independent
registers. The selector either emits it, or instead removes it
completely, while both raw registers pass through intact. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Memory.Port
open Subst
open Drift (Sends)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

def piece : Digit → Tape
  | ⟨0,_⟩ => [2,0,0,0,1,1,2,2,2,2,0,2,1,1,2,1,2,2,2,2,0,2,2,2,2]
  | ⟨1,_⟩ => [2,2,1,4,1,1,1,4,4,3,1,1,1,2,0,1,0,3,0,0,0,2,2,3,0,3,3,1,0,0,0,1]
  | ⟨2,_⟩ => [2,4,0,0,0,2,2,2,0,0,3,2,3,3,0,2,0,1,0,0,3,1,0,2,2,3,2,2,1]
  | ⟨3,_⟩ => [2,0,1,1,2,2,2,2,0,2,1,1,2,1,2,2,2,2,0,0,0,2,2,2,2]
  | _ => [2,0,0,0,2,1,1,1,1,2,4,4,0,0,1,0,0,4,2,0,0,0,2,4,4,0,0,0,1]

def packet (d : Digit) := Drift.single (piece d)
def install (v : Tape) := v.flatMap packet
def selectWord (b : Bool) (v : Tape) := if b then [] else v

theorem letter (d : Digit) (b : Bool) :
    Sends (interior b) (packet d) (interior b) (selectWord b [d]) := by
  apply Reel.sound
  cases b <;> decide +revert +kernel

theorem emit (v : Tape) (b : Bool) :
    Sends (interior b) (install v) (interior b) (selectWord b v) := by
  induction v with
  | nil => cases b <;> exact Sends.empty _
  | cons d v ih =>
    have z := (letter d b).join ih
    cases b <;> exact z

def cable (v : Tape) (n m : Nat) := start++data n++install v++data m++finish
def taps (b : Bool) (v : Tape) (n m : Nat) := data n++selectWord b v++data m

theorem pulse (v : Tape) (b : Bool) (n m : Nat) :
    Sends (Launch.pulses b) (Launch.cut b++cable v n m) (route b) (taps b v n m) := by
  have e := ((((first b).join (retain b n)).join (emit v b)).join (retain b m)).join (last b)
  simpa only [cable,taps,List.append_assoc,List.nil_append,List.append_nil] using e

def input (f : Bool → Tape) (b : Bool) (v : Tape) (n m : Nat) :=
  Launch.left f++b::false::Energy.literal 4 (cable v n m)
def initial (f : Bool → Tape) (b : Bool) (v : Tape) (n m : Nat) :=
  scan 0 (input f b v n m)
def result (f : Bool → Tape) (b : Bool) (v : Tape) (n m : Nat) :=
  State.mk (cursor b) (f b++taps b v n m)

theorem installed (f : Bool → Tape) (b : Bool) (v : Tape) (n m : Nat) :
    initial f b v n m=⟨4,Ramp.block f++(Launch.cut b++cable v n m)⟩ := by
  have e : scan 0 [false,false,false,b,false]=⟨0,Launch.cut b⟩ := by cases b <;> rfl
  have a : input f b v n m=Energy.literal 0 (Ramp.block f)++
      ([false,false,false,b,false]++Energy.literal 4 (cable v n m)) := by
    rw [input,Launch.left,List.append_assoc];rfl
  rw [initial,a,scan.append,Energy.install]
  change pre _ (scan 0 (_++_))=_
  rw [scan.append,e]
  change pre _ (pre _ (scan 0 (Energy.literal 4 _)))=_
  rw [Energy.install];rfl

theorem run (f : Bool → Tape) (b : Bool) (v : Tape) (n m : Nat) :
    turns (initial f b v n m) (Launch.delay b)=result f b v n m := by
  rw [installed]
  have e := (Ramp.fire (b:=b) (k:=Ramp.label b) (by cases b <;> rfl) f).join (pulse v b n m)
  change Sends (Launch.pulses b) _ _ _ at e
  have r := Fifo.Scale.closes (p:=4) (q:=cursor b) (i:=Launch.pulses b)
    (a:=Ramp.block f++(Launch.cut b++cable v n m)) (by rw [e.1];cases b <;> rfl)
  rw [e.2,show (Launch.pulses b).length=Launch.delay b from Ramp.span _] at r
  exact r

theorem binary (f : Bool → Tape) (b : Bool) (v : Tape) (n m : Nat) :
    let x := input f b v n m
    read x (stamp x (Launch.delay b))=result f b v n m := by
  dsimp only
  rw [Fifo.exact]
  exact run _ _ _ _ _

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Memory.Port
