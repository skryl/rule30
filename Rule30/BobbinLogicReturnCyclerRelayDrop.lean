import Rule30.BobbinLogicReturnCyclerRelay

/-! A common release translates each stored high into a literal 3.
Only the last entering phase differs from the writing pulse. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay
open Action (act rep)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 5700000

def finalPhase : Tape := [0,0,2,0,3,3]
def released : Tape := [4,1,2,3,3,0]
def meterPhase (b : Bool) := if b then [0,2,4,0,2,2] else finalPhase
def markL (b : Bool) : Tape := if b then [0,4,4,2,3,2,3,0,1,2,3,0,2,1,1,3,2,4,0,4,4,0,4,4,0,4,4,0,4,4,0,4,3,3,3,4,0,2,4,0,2,4,0,2,4,0,0,1,3,4,0,1,4,0,1,2,3,2,3,0,0,2,2,3,0,1,4,1,2,1,0,0,1,1,2,3,3,4,1,3,4,3,4,4,0,4,4,4,1,4,1,2,4,1,4,1,2,4,1,2,4,1,4,4,0,2,1,2,1,2,3,2,2,4,4,1,2,1,0,0,1,1,3,4,3,4,1,3,2,4,4,4,1,2,4,1,0,1,0,4,0,0,4,4,0,4,0,1,1,3,4,3] else []
def markR (b : Bool) : Tape := if b then [0,1,1,2,1,3,4,3,4,1,1,3,4,0,4,4,0,1,4,4,1,0,0,2,1,1,3,1,3,2,3,0,4,0,4,0,1,0,0,4,0,1,0,0,4,0,1,0,0,1,2,1,3,4,0,1,4,1,2,1,1,2,1,4,1,0,1,1,0,1,1,2,4,4,1,4,1,0,1,0,2,1,3,2,3,3,4,0,4,0,3,0,1,2,1,0,1,2,2,3,1,1,3,4,4,0,0,1,1,2,2,3,1,2,3,2,0,2,0,2,1,2,2,0,2,1,2,2,1,2,0,0,2,0,2,2,1,2,2,3,4,4,0,4,1,1,3,4,3,3,4,4,1,2,2,3,2,3,0,1,0,1,2,1,2,3,2,1,2,3,0,1,2,3] else [1,2,1,2,4,1,2,4,1,2,0]
def fields (b : Bool) (n : Nat) := markL b++Reel.ticks 3 n++markR b

theorem startRead (b : Bool) :
    Sends finalPhase (guardL b) (meterPhase b) (markL b) := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem endRead (b : Bool) :
    Sends (meterPhase b) (guardR b) released (markR b) := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem shift (b : Bool) :
    Sends (meterPhase b) [0] (meterPhase b) [3] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem transfer (b : Bool) (n : Nat) :
    Sends finalPhase (data b n) released (fields b n) :=
  ((startRead b).join (Reel.copies (shift b) n)).join (endRead b)

def request (k : Nat) := rep sourcePhase k++finalPhase
def reply (k : Nat) := rep targetPhase k++released
def clock (k : Nat) := rep [0,2,0,3,0,0] k++[0,2,0,3,3,4]

theorem size (k : Nat) :
    (request k).length=6*k+6 ∧ (reply k).length=6*k+6 ∧ (clock k).length=6*k+6 := by
  induction k with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    simp only [request,reply,clock,rep,List.append_assoc,List.length_append,
      show sourcePhase.length=6 from rfl,show targetPhase.length=6 from rfl,
      show finalPhase.length=6 from rfl,show released.length=6 from rfl,
      List.length_cons,List.length_nil] at *
    omega

theorem fit (k : Nat) : 0::clock k=request k++[4] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change 0::(([0,2,0,3,0,0]++rep [0,2,0,3,0,0] k)++[0,2,0,3,3,4]) =
      ((sourcePhase++rep sourcePhase k)++finalPhase)++[4]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    rw [clock,request,List.append_assoc] at ih
    rw [ih]
    rfl

def install (k : Nat) (z : Tape) := Drift.convert (reply k) (clock k) z

theorem supplies (k : Nat) (z : Tape) :
    Sends (reply k) (install k z) (clock k) z :=
  Drift.realizes _ _ _ ((size k).2.1.trans (size k).2.2.symm)

theorem expose (b : Bool) (k n : Nat) (z : Tape) :
    turns ⟨0,data b n++install k z⟩ (6*k+6)=⟨4,fields b (count b k n)++z⟩ := by
  have h := ((run b k n).thenRun (transfer b (count b k n))).join (supplies k z)
  change Sends (request k) _ _ _ at h
  have g := Scale.closes (p:=0) (q:=4) (i:=request k) (a:=data b n++install k z)
    (by rw [h.1,fit])
  rw [(size k).1,h.2] at g
  exact g

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay
