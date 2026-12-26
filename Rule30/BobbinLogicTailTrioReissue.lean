import Rule30.BobbinLogicTailTrioEcho

/-! Two charges of the same live strip, with a reset between them.
A digit-dependent affine operation writes a new quantity from the
quotient. After that quantity is decoded, the aged strip controls the
next program and rear cursor. Both outer arms are independent of the
digit. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Latch.Feedback.Steering.Echo
open Drift (Sends)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 2700000

def roundTrip := active ++ reset
def latch (b : Bool) := roundTrip ++ (if b then roundTrip else [0,0] ++ active)

theorem twice (b : Bool) :
    Sends (latch b) (strip true) (latch b) (strip b) := by
  obtain ⟨x,y⟩ := charge 1
  rw [show Action.rep (strip true) 1=strip true from List.append_nil _,
      show Action.rep (strip false) 1=strip false from List.append_nil _] at x y
  have e := x.thenRun y
  cases b
  · have h : Sends [0,0] (strip true) [0,0] (strip true) := by
      apply Reel.sound
      decide +kernel
    exact e.thenRun (h.thenRun x)
  exact e.thenRun e

def window (k : Nat) (i : Site) :=
  rest (Control.count k-11) ++ latch (decide (i=1))

def baseline (k : Nat) : Site → Tape := fun _ => rest (Control.count k)

theorem aligned (k : Nat) (i : Site) :
    (baseline k i).length = (window k i).length := by
  have e (b : Bool) : (latch b).length=22 := by cases b <;> rfl
  rw [window,baseline,List.length_append,e,Control.restLength,Control.restLength,Control.count]
  omega

def field (k : Nat) :=
  Latch.steer (baseline k) (window k) [] ++ strip true ++
    Latch.steer (window k) (baseline k) []

theorem set (k : Nat) (b : Bool) :
    Sends (quiet (index b) (Control.count k)) (field k)
      (quiet (index b) (Control.count k)) (strip b) := by
  have v : Sends (history (index b) ++ window k (index b)) (strip true)
      (history (index b) ++ window k (index b)) (strip b) := by
    rw [window,show decide (index b=1)=b by cases b <;> decide,←List.append_assoc]
    exact (bank (index b) (Control.count k-11) [true,false]).thenRun (twice b)
  have a := Latch.direct b (baseline k) (window k) [] (aligned k _)
  have z := Latch.direct b (window k) (baseline k) [] (aligned k _).symm
  have g := (a.join v).join z
  rw [List.nil_append,List.append_nil] at g
  exact g

variable {h k : Nat}

def loader (T : Control.Table h k) (q : Word) (f : Bool → Tape) (p : Bool → Digit) :=
  Hold.front (Control.row T q) (Control.count k) (fun _ => (pair f p).west) ++
    shell (field k) ++
  Hold.back (Control.row T q) (Control.count k) (fun _ => (pair f p).east)

theorem compute (T : Control.Table h k) (q : Word) (f : Bool → Tape)
    (p : Bool → Digit) (b : Bool) (x : Nat) :
    turns (board (loader T q f p) (5*x+digit (index b))) (Control.ticks k) =
      board ((pair f p).load (strip b)) (5*Factor.eval (T q b).op x+3) := by
  have a := pass (Control.row T q) (Control.count k) (fun _ => (pair f p).west)
    (fun _ => (pair f p).east) (index b) (admissible b) (Control.rowFits T q b)
    (set k b) x
  rw [Control.durationRow,Control.entry,Control.low] at a
  exact a

def duration (k : Nat) := Control.ticks k + 46

theorem perform (T : Control.Table h k) (q : Word) (f : Bool → Tape)
    (p : Bool → Digit) (b : Bool) (x : Nat) :
    turns (board (loader T q f p) (5*x+digit (index b))) (duration k) =
      (⟨p b,packet (Factor.eval (T q b).op x) ++ f b⟩ : State) := by
  rw [duration,turns.add,compute,decode]

def seed (T : Control.Table h k) (q : Word) (f : Bool → Tape)
    (p : Bool → Digit) (n : Nat) := Trio.tape (loader T q f p) n

theorem source (T : Control.Table h k) (q : Word) (f : Bool → Tape)
    (p : Bool → Digit) (b : Bool) (x : Nat) :
    let a := seed T q f p (5*x+digit (index b))
    read a (stamp a (duration k)) =
      (⟨p b,packet (Factor.eval (T q b).op x) ++ f b⟩ : State) := by
  dsimp only
  rw [Fifo.exact,seed,Trio.tape,Energy.install]
  exact perform T q f p b x

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Latch.Feedback.Steering.Echo
