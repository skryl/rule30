import Rule30.BobbinLogicTailMirrorCarryGate

/-! A four-sweep decoder for two independently chosen source continuations.
The two input views differ by a uniform translation of exactly one.
Both leave the old unary population intact. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Select
open Drift (Sends)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 22000

def view (b : Bool) (w : Tape) := if b then Suffix.rotate 1 w else w
def clock (b : Bool) : Tape := if b then [0,1,1,0] else [4,3,0,1]
def entry (b : Bool) : Tape := if b then [0,1,1,1] else [4,3,0,1]
def slot (b : Bool) : Tape := if b then [0,1,1,4] else [2,3,2,3]
def exit (b : Bool) : Tape := if b then [1,1,0,4] else [3,0,1,4]

def front : Tape := [2,2,2,3,2,2,3,3,2,0,0,0,2,2,2,0,0,0,0,2,2,2,4,2,2,0,0,0,0,2]
def rear : Tape := [2,2,2,0,2,0,2,2,0,0,0,3,0,0,0,0,1,1,1,0,0,0,1,1,0,0,0,0]

def packet : Bool → Digit → Tape
  | false, ⟨0,_⟩ => [2,2,2,0,0,2,0,2,2,0,0,0,0,2,2,2,2,1,2,0,2,2,2,0,0,0,0,2,2,2,2,0,0,2,2]
  | false, ⟨1,_⟩ => [2,2,2,0,0,0,2,0,2,2,0,0,0,0,2,2,2,2,1,2,0,2,2,2,0,0,0,0,2,2,2,2,0,2,2]
  | false, ⟨2,_⟩ => [2,2,2,0,0,0,0,2,0,2,2,0,0,0,0,2,2,2,2,1,2,0,2,2,2,0,0,0,0,2]
  | false, ⟨3,_⟩ => [2,2,2,2,0,2,2,0,0,0,0,2,2,2,2,1,2,0,2,2,2,0,0,0,0,2,2,2,2,0,0,0,0,2,2]
  | false, _ => [2,2,2,0,2,0,2,2,0,0,0,0,2,2,2,2,1,2,0,2,2,2,0,0,0,0,2,2,2,2,0,0,0,2,2]
  | true, ⟨0,_⟩ => [2,2,1,2,2,2,2,0,0,0,0,2,2,2,0,0,0,2,2,2,0,2,2,0,2,2,2,2,0,0,0,0,2,2]
  | true, ⟨1,_⟩ => [2,2,2,0,2,2,2,2,1,2,2,2,2,0,0,0,0,2,2,2,0,0,0,2,2,2,0,2,2,0,2,2,2,2,0,0,0,2,2]
  | true, ⟨2,_⟩ => [2,2,2,0,0,2,2,2,2,1,2,2,2,2,0,0,0,0,2,2,2,0,0,0,2,2,2,0,2,2,0,2,2,2,2,0,0,2,2]
  | true, ⟨3,_⟩ => [2,2,2,0,0,0,2,2,2,2,1,2,2,2,2,0,0,0,0,2,2,2,0,0,0,2,2,2,0,2,2,0,2,2,2,2,0,2,2]
  | true, _ => [2,2,2,0,0,0,0,2,2,2,2,1,2,2,2,2,0,0,0,0,2,2,2,0,0,0,2,2,2,0,2,2,0,2]

def body (f : Bool → Tape) :=
  (f false).flatMap (packet false)++(f true).flatMap (packet true)

def code (f : Bool → Tape) := front++body f++rear

theorem fork (a b : Bool) (d : Digit) :
    Sends (slot b) (view b (packet a d)) (slot b) (if a=b then [d] else []) := by
  apply Reel.sound
  cases a <;> cases b <;> decide +revert +kernel

theorem beginAt (b : Bool) : Sends (entry b) (view b front) (slot b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem endAt (b : Bool) : Sends (slot b) (view b rear) (exit b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem append (b : Bool) (x y : Tape) : view b (x++y)=view b x++view b y := by
  cases b <;> simp [view,Suffix.rotate]

theorem half (a b : Bool) (u : Tape) :
    Sends (slot b) (view b (u.flatMap (packet a))) (slot b) (if a=b then u else []) := by
  induction u with
  | nil =>
    simp only [List.flatMap_nil,ite_self]
    cases b <;> exact Sends.empty _
  | cons d u ih =>
    rw [List.flatMap_cons,append]
    have g := (fork a b d).join ih
    by_cases e : a=b <;> simpa [e] using g

theorem dispatch (b : Bool) (f : Bool → Tape) :
    Sends (slot b) (view b (body f)) (slot b) (f b) := by
  rw [body,append]
  have k := (half false b (f false)).join (half true b (f true))
  cases b <;> simpa using k

theorem deliver (b : Bool) (f : Bool → Tape) :
    Sends (entry b) (view b (code f)) (exit b) (f b) := by
  rw [code,append,append]
  simpa only [List.nil_append,List.append_nil] using
    ((beginAt b).join (dispatch b f)).join (endAt b)

theorem retain (b : Bool) : Sends (clock b) [1] (clock b) [1] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem readMark (b : Bool) : Sends (clock b) (Gate.last .zero b) (entry b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem product (r : Bank) (f : Bool → Tape) :
    Sends (clock r.low) ((ones r.units++Gate.last .zero r.low)++view r.low (code f))
      (exit r.low) (ones r.units++f r.low) := by
  simpa only [List.append_nil] using
    ((keep (retain r.low) r.units).join (readMark r.low)).join (deliver r.low f)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Select
