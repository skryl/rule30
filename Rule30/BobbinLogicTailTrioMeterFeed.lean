import Rule30.BobbinLogicTailTrioMeterNext

/-! A computed digit controls the time spent writing a blank meter.
Both paths then erase the same flanks and use the common meter reader. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Latch.Feedback.Steering.Meter.Feed
open Drift (Sends)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 2700000

def marks (b : Bool) : Nat := if b then 3 else 4
def path (b : Bool) : Tape := (if b then [1,1,1] else [4,4,4]) ++ heat 3

theorem emit (b : Bool) : Sends (path b) (meter 0) (path b) (meter (marks b)) := by
  cases b
  · exact writes 0 4
  have a : Sends [1,1,1] (meter 0) [1,1,1] (meter 0) := ⟨rfl,rfl⟩
  exact a.thenRun (writes 0 3)

def window (k : Nat) (i : Site) :=
  rest (Control.count k-6) ++ path (decide (i=1))

theorem aligned (k : Nat) (i : Site) :
    (Echo.baseline k i).length = (window k i).length := by
  have e (b : Bool) : (path b).length=12 := by cases b <;> rfl
  rw [window,Echo.baseline,List.length_append,e,Control.restLength,Control.restLength,Control.count]
  omega

def field (k : Nat) :=
  Latch.steer (Echo.baseline k) (window k) [] ++ meter 0 ++
    Latch.steer (window k) (Echo.baseline k) []

theorem write (k : Nat) (b : Bool) :
    Sends (quiet (index b) (Control.count k)) (field k)
      (quiet (index b) (Control.count k)) (meter (marks b)) := by
  have v : Sends (history (index b) ++ window k (index b)) (meter 0)
      (history (index b) ++ window k (index b)) (meter (marks b)) := by
    rw [window,show decide (index b=1)=b by cases b <;> decide,←List.append_assoc]
    exact (bank (index b) (Control.count k-6) [true]).thenRun (emit b)
  have a := Latch.direct b (Echo.baseline k) (window k) [] (aligned k _)
  have z := Latch.direct b (window k) (Echo.baseline k) [] (aligned k _).symm
  have g := (a.join v).join z
  rw [List.nil_append,List.append_nil] at g
  exact g

variable {h k : Nat}

def loader (T : Control.Table h k) (q : Word) (f : Bool → Tape) (p : Bool → Digit) :=
  Hold.front (Control.row T q) (Control.count k) (fun _ => (timed 0 f p).west) ++
    shell (field k) ++
  Hold.back (Control.row T q) (Control.count k) (fun _ => (timed 0 f p).east)

theorem compute (T : Control.Table h k) (q : Word) (f : Bool → Tape)
    (p : Bool → Digit) (b : Bool) (x : Nat) :
    turns (board (loader T q f p) (5*x+digit (index b))) (Control.ticks k) =
      board ((timed 0 f p).load (meter (marks b))) (5*Factor.eval (T q b).op x+3) := by
  have a := pass (Control.row T q) (Control.count k) (fun _ => (timed 0 f p).west)
    (fun _ => (timed 0 f p).east) (index b) (admissible b) (Control.rowFits T q b)
    (write k b) x
  rw [Control.durationRow,Control.entry,Control.low] at a
  exact a

def start (T : Control.Table h k) (q : Word) (f : Bool → Tape)
    (p : Bool → Digit) (n : Nat) := Trio.tape (loader T q f p) n

theorem relay (T : Control.Table h k) (q : Word) (f : Bool → Tape)
    (p : Bool → Digit) (b : Bool) (x l : Nat) :
    let a := start T q f p (5*x+digit (index b))
    let c := seed 0 f p (Factor.eval (T q b).op x) (marks b)
    read a (stamp a (Control.ticks k+l)) = read c (stamp c l) := by
  dsimp only
  rw [Fifo.exact,Fifo.exact,start,seed,Trio.tape,Trio.tape,Energy.install,Energy.install]
  rw [turns.add]
  exact congrArg (fun s => turns s l) (compute T q f p b x)

theorem perpetual (T : Control.Table h k) (q : Word) (b : Bool) (x l : Nat) :
    let a := start T q command.rear command.cursor (5*x+digit (index b))
    read a (stamp a (Control.ticks k+(46+12*l))) =
      showAt b (Factor.eval (T q b).op x) l := by
  have e := relay T q command.rear command.cursor b x (46+12*l)
  exact e.trans (sustain 0 _ (marks b) (j:=3) (b:=b) (by cases b <;> rfl) l)

theorem arithmetic (b : Bool) (z : Nat) :
    let a := start Echo.sample [false]
      (fun c => Echo.resume [c] ((Control.supply Echo.sample 1).load [])) (fun _ => 3)
      (5*(5*z)+digit (index b))
    read a (stamp a 901) = Control.state [true] [] (Echo.second b z) := by
  have e := relay Echo.sample [false]
    (fun c => Echo.resume [c] ((Control.supply Echo.sample 1).load [])) (fun _ => 3) b (5*z) 601
  dsimp only at e ⊢
  have h : Factor.eval (Echo.sample [false] b).op (5*z)=5*(2*z)+1 := by
    change 2*(5*z)+1=5*(2*z)+1
    omega
  rw [h] at e
  have d : Echo.second b z=answer b (2*z) := by
    cases b
    · change 4*z+1=2*(2*z)+1
      omega
    change 6*z+3=3*(2*z)+3
    omega
  rw [d]
  exact e.trans (operate 0 (2*z) (marks b) (j:=3) (b:=b) (by cases b <;> rfl))

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Latch.Feedback.Steering.Meter.Feed
