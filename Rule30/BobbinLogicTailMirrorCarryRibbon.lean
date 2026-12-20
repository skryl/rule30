import Rule30.BobbinLogicTailMirrorCarryPorts

/-! A five-sweep branch decoder with a common location for arbitrary
binary data. The ten individual packet certificates allow literal
words on either side, with separate exit cursors on the two paths. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Ribbon
open Drift (Sends)
open Select (view)
open Action (rep)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

def clock (b : Bool) : Tape := if b then [0,0,3,2,0] else [4,3,1,0,0]
def entry (b : Bool) : Tape := if b then [0,0,3,3,0] else [4,3,1,0,0]
def slot (b : Bool) (p : Digit) : Tape := if b then [0,0,0,4,p] else [0,1,0,4,p]
def going (b : Bool) (p : Digit) : Tape := if b then [0,3,2,0,p] else [3,1,0,0,p]

def front : Tape := [2,2,1,2,2,2,1,3,0,0,0,3,1,1,1,1,2,2,1,4,1,1,2,3,2,2,3,4,4,0,0,3,2,2,2,3,0,0,4,2,2,2,0,2,2,2,2]
def rear : Tape := [2,2,1,1,4,4,2,2,2,2,0,0,0,2,3,1,1,2,2,2,2,1,0,2,2,0,0,0,0,2,0,1,1,1,2,2,2,1,1,2,2,2,0,0,3,2,0,2,2,2,2,3]
def kick : Bool → Tape
  | false => [2,2,1,1,4,4,2,2,2,2,0,0,0,2,3,1,2,2,0,0,0,3,2,0,3,0,3,2,2,1,1,1,1,2,2,2,3,2,2,1,1,2,2,2]
  | true => [2,2,1,1,4,4,2,2,2,2,0,0,0,2,3,1,2,2,0,1,1,1,2,1,1,4,2,1,1,2,2,2,3,0,0,2,3,0,0,3,2,2,2,3,0,0,4,2,2,2,2,1,2,2,2]

def packet : Bool → Digit → Tape
  | false, ⟨0,_⟩ => [2,2,1,1,4,1,1,1,2,4,0,0,2,3,0,0,0,1,3,3,0,0,0,0,1,1,1,0,0,2,1,1,0,0,0,1,1,0,0,3,0,3,4,2,0,0,2,2,2,2]
  | false, ⟨1,_⟩ => [2,0,0,1,0,0,0,2,4,4,2,0,0,0,2,2,3,0,0,0,4,1,1,2,2,2,0,3,2,2,3,4,0,0,3,2,2,2,3,0,0,4,2,2,2,0,2,2,2,2]
  | false, ⟨2,_⟩ => [2,2,1,1,2,2,2,3,2,0,0,2,2,2,2,0,3,2,0,0,0,0,2,2,2,1,2,3,0,0,0,0,1,0,3,2,1,1,2,2,2,2,3,2,0,0,2,2,2,2]
  | false, ⟨3,_⟩ => [2,2,1,1,2,2,2,3,2,2,1,2,2,2,1,1,2,0,2,1,2,2,3,2,3,0,0,0,0,3,2,2,2,3,0,0,4,2,2,2,0,2,2,2,2]
  | false, _ => [2,2,1,1,4,4,2,0,0,2,2,0,0,0,3,1,2,3,0,0,2,2,2,1,0,0,0,2,3,4,4,0,0,3,2,2,2,3,0,0,4,2,2,2,0,2,2,2,2]
  | true, ⟨0,_⟩ => [2,2,1,1,4,1,1,1,2,1,1,0,0,0,4,0,0,0,2,3,0,0,1,1,3,2,3,4,0,0,4,0,0,3,2,2,2,3,0,0,4,2,2,2,0,2,2,2,2]
  | true, ⟨1,_⟩ => [2,2,1,3,2,2,0,0,0,0,2,2,2,1,1,1,1,0,2,2,2,3,0,3,0,4,0,0,4,0,0,3,2,2,2,3,0,0,4,2,2,2,0,2,2,2,2]
  | true, ⟨2,_⟩ => [2,0,0,0,0,3,1,1,1,0,0,1,2,1,1,1,1,2,2,0,0,0,0,3,2,3,0,3,2,2,1,1,1,1,2,2,2,3,2,0,0,2,2,2,2]
  | true, ⟨3,_⟩ => [2,2,1,1,4,4,2,2,2,2,0,0,0,2,3,1,2,2,0,3,2,0,0,0,0,3,0,0,3,3,3,4,3,2,2,2,2,0,2,3,4,0,0,3,2,2,2,3,0,0,4,2,2,2,0,2,2,2,2]
  | true, _ => [2,2,1,1,4,1,1,1,2,4,0,0,2,3,0,0,0,1,2,1,2,1,1,2,2,2,1,1,0,0,0,0,4,1,1,3,0,2,1,3,0,0,3,2,2,2,3,0,0,4,2,2,2,0,2,2,2,2]

theorem beginAt (b : Bool) : Sends (entry b) (view b front) (slot b 0) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem endAt (b : Bool) (p : Digit) :
    Sends (slot b p) (view b rear) (going b p) [] := by
  apply Reel.sound
  cases b <;> decide +revert +kernel

theorem fork (a b : Bool) (d : Digit) :
    Sends (slot b 0) (view b (packet a d)) (slot b 0) (if a=b then [d] else []) := by
  apply Reel.sound
  cases a <;> cases b <;> decide +revert +kernel

theorem step (a b : Bool) (p : Digit) :
    Sends (slot b p) (view b (kick a)) (slot b (if a=b then p+1 else p)) [] := by
  apply Reel.sound
  cases a <;> cases b <;> decide +revert +kernel

theorem half (a b : Bool) (u : Tape) :
    Sends (slot b 0) (view b (u.flatMap (packet a))) (slot b 0) (if a=b then u else []) := by
  induction u with
  | nil =>
    simp only [List.flatMap_nil,ite_self]
    cases b <;> exact Sends.empty _
  | cons d u ih =>
    rw [List.flatMap_cons,Select.append]
    have g := (fork a b d).join ih
    by_cases e : a=b <;> simpa [e] using g

def body (f : Bool → Tape) :=
  (f false).flatMap (packet false)++(f true).flatMap (packet true)

theorem emit (b : Bool) (f : Bool → Tape) :
    Sends (slot b 0) (view b (body f)) (slot b 0) (f b) := by
  rw [body,Select.append]
  have k := (half false b (f false)).join (half true b (f true))
  cases b <;> simpa using k

theorem shift (a b : Bool) (p : Digit) (n : Nat) :
    Sends (slot b p) (view b (rep (kick a) n)) (slot b (if a=b then p+phase n else p)) [] := by
  induction n generalizing p with
  | zero =>
    rw [(show ∀d : Digit,d+phase 0=d by decide) p,ite_self]
    cases b <;> exact Sends.empty _
  | succ n ih =>
    rw [rep,Select.append,phase.add]
    have e := (step a b p).join (ih (if a=b then p+1 else p))
    by_cases h : a=b
    · simpa only [if_pos h,List.nil_append,
        (show ∀x y : Digit,x+1+y=x+(y+1) by decide) p] using e
    simpa only [if_neg h,List.nil_append] using e

def tuning (f : Bool → Digit) :=
  rep (kick false) (f false).val++rep (kick true) (f true).val++rear

theorem tuned (b : Bool) (f : Bool → Digit) :
    Sends (slot b 0) (view b (tuning f)) (going b (f b)) [] := by
  rw [tuning,Select.append,Select.append]
  have e := (shift false b 0 (f false).val).join
    (shift true b (if false=b then 0+phase (f false).val else 0) (f true).val)
  have u : ∀x y : Digit,∀a : Bool,
      (if true=a then (if false=a then 0+phase x.val else 0)+phase y.val
       else (if false=a then 0+phase x.val else 0))=if a then y else x := by decide
  rw [u _ _ b,show (if b then f true else f false)=f b by cases b <;> rfl] at e
  exact e.join (endAt b (f b))

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Ribbon
