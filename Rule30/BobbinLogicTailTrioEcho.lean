import Rule30.BobbinLogicTailTrioMotion

/-! Preserve a two- or seven-label decision while the operand is
decoded to a fresh population. The same right controller then reads
the aged decision into the rear cursor and an arbitrary successor.
The full population remains at the front on either route. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Latch.Feedback.Steering.Echo
open Drift (Sends convert realizes)
open Action (rep)
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

def warm : Tape := List.replicate 36 4
def middle (b : Bool) := [0,0] ++ (history (signal b) ++ [0])
def inlet (b : Bool) : Tape := if b then [0,1,0,1,0,0,2] else [1,4,4,3,3,0,0]
def outlet (b : Bool) : Tape := if b then [0,0,1,1,2,2,2] else [1,1,1,4,3,4,0]
def after (b : Bool) : Tape := if b then [2,0] else [0,0]
def inward (b : Bool) := [0,0] ++ (inlet b ++ [0])
def outward (b : Bool) := [0] ++ (outlet b ++ after b)
def next (b : Bool) (p : Digit) := [0] ++ (history (signal b) ++ [0,p])
def before : Tape := [2,2,1,2,1,1,2,2,1,1,0,0,0,0,2,0,0,1,1,1]
def behind : Tape := [0,1,1,1,4,2,1,1,1,0,1,2,2,2,1,1,0,0,0,0,2,2,2,2]

theorem gate (b : Bool) :
    Sends (warm ++ inward b) (strip b) (warm ++ outward b) [] ∧
    Sends (pulse (signal b)) before (inlet b) [] ∧
    Sends (outlet b) behind (pulse (signal b)) [] := by
  refine ⟨?_,?_,?_⟩ <;> apply Reel.sound <;> decide +revert +kernel

def front := convert [0,0] [0,0] (rightLink ++ before)

def arm (f : Bool → Tape) (p : Bool → Digit) (i : Site) : Tape :=
  let b := decide (i=0)
  convert (after b) [0,p b] (f b)

def rear (f : Bool → Tape) (p : Bool → Digit) :=
  convert [0] [0] (behind ++ select (arm f p) ++ leftLink)

theorem steer (f : Bool → Tape) (p : Bool → Digit) (b : Bool) :
    Sends (middle b) front (inward b) [] ∧
    Sends (outward b) (rear f p) (next b (p b)) (f b) := by
  obtain ⟨_,x,y⟩ := gate b
  obtain ⟨a,z⟩ := connect (signal b) (admissible (!b))
  have west := (z.join x).thenRun (Sends.empty [0])
  have h := choose (signal b) (arm f p)
  rw [arm,show decide (signal b=0)=b by cases b <;> decide] at h
  have g := h.thenRun (realizes _ _ _ (by cases b <;> rfl))
  have east := ((y.thenRun (Sends.empty (after b))).join g).join
    (a.thenRun (Sends.empty [0,p b]))
  rw [List.nil_append,List.append_nil] at east
  exact ⟨(realizes [0,0] [0,0] _ rfl).thenRun west,
    (realizes [0] [0] _ rfl).thenRun east⟩

def pair (f : Bool → Tape) (p : Bool → Digit) : Pair :=
  ⟨convert (leaving 0) warm front,convert warm ((entering 0).tail ++ [0]) (rear f p)⟩

theorem relay (f : Bool → Tape) (p : Bool → Digit) (b : Bool) :
    Sends (leaving 0 ++ middle b) ((pair f p).load (strip b))
      (((entering 0).tail ++ [0]) ++ next b (p b)) (f b) := by
  obtain ⟨a,z⟩ := steer f p b
  have h := ((realizes (leaving 0) warm front rfl).thenRun a).join (gate b).1
  exact h.join ((realizes warm ((entering 0).tail ++ [0]) (rear f p) rfl).thenRun z)

theorem extract (b : Bool) (n : Nat) :
    Sends (entering 0 ++ middle b) (rep unit (5*n+3)) (leaving 0 ++ middle b) (packet n) := by
  have a : Sends (entering 0) (rep unit (5*n+3)) (leaving 0) (packet n) := by
    rw [Nat.add_comm,rep.add,rep.mul]
    exact (head 0).join (Scale.copies (Trio.body 0) n)
  have h : Sends (middle b) [2] (middle b) [2] := by
    apply Reel.sound
    decide +revert +kernel
  exact a.thenRun (Scale.copies h n)

theorem decode (f : Bool → Tape) (p : Bool → Digit) (b : Bool) (n : Nat) :
    turns (board ((pair f p).load (strip b)) (5*n+3)) 46 =
      (⟨p b,packet n ++ f b⟩ : State) := by
  have h := (extract b n).join (relay f p b)
  have e : 0::(((entering 0).tail ++ [0]) ++ next b (p b)) =
      (entering 0 ++ middle b) ++ [p b] := by cases b <;> rfl
  have j := Scale.closes (p:=0) (q:=p b) (i:=entering 0 ++ middle b)
    (a:=(board ((pair f p).load (strip b)) (5*n+3)).ones)
    ((congrArg (List.cons 0) h.1).trans e)
  rw [show (entering 0 ++ middle b).length=46 by cases b <;> rfl] at j
  exact j.trans (congrArg (fun s => (⟨p b,s⟩ : State)) h.2)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Latch.Feedback.Steering.Echo
