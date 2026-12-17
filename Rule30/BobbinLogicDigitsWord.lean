import Rule30.BobbinLogicDigits

/-! Literal templates with two unary holes. A selection reads the residue
of the first hole. Fresh exterior programs keep phase four at every
boundary, permitting any finite family of selections in parallel. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Quinary
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends flat)
open Reel (ticks)
set_option Elab.async false

inductive Form
  | literal (t : Tape)
  | head
  | size
  | join (a b : Form)

def eval (w : Word) : Form → Tape
  | .literal t => t
  | .head => ticks 0 (first w)
  | .size => ticks 0 (place w)
  | .join a b => eval w a ++ eval w b

def translate (s t : Tape) := Drift.convert s t []

def frame (s t : Tape) (f : Form) : Form :=
  .join (.join (.literal (translate (flat s.length) s)) f)
    (.literal (translate t (flat t.length)))

theorem frame_ok {s t v : Tape} {d : Nat} {w : Word} {f : Form}
    (e : s.length = d) (h : Sends s (eval w f) t v) :
    Sends (flat d) (eval w (frame s t f)) (flat d) v := by
  have g := Reel.Dial.enclose_ok (N:=0) (f:=.literal (eval w f)) e h [] []
  rw [List.nil_append,List.append_nil] at g
  exact g

def constant (d : Nat) (u : Tape) : Form := .literal (Drift.deposit d u)

theorem constant_ok (w : Word) (d : Nat) (u : Tape) :
    Sends (flat d) (eval w (constant d u)) (flat d) u := Drift.deposit_ok _ _

def zeros (k : Nat) : Tape := List.replicate k 0

theorem held (k n : Nat) : Sends (zeros k) (ticks 0 n) (zeros k) (ticks 0 n) := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have a : Sends [0] [0] [0] [0] := by apply Reel.sound; decide
    exact (Reel.copies a n).thenRun ih

def keep (d : Nat) (f : Form) := frame (zeros d) (zeros d) f

theorem keep_ok {f : Form} {n : Nat} {w : Word} (h : eval w f = ticks 0 n) (d : Nat) :
    Sends (flat d) (eval w (keep d f)) (flat d) (ticks 0 n) := by
  apply frame_ok (by rw [zeros,List.length_replicate])
  rw [h]
  exact held d n

def feed : Reel.Dial.Form → Form
  | .literal u => constant 1 u
  | .pulse => frame [3] [3] .head
  | .join a b => .join (feed a) (feed b)

theorem feed_ok (w : Word) (f : Reel.Dial.Form) :
    Sends (flat 1) (eval w (feed f)) (flat 1) (Reel.Dial.material (first w) f) := by
  induction f with
  | literal u => exact constant_ok ..
  | pulse =>
    have h : Sends [3] [0] [3] [3] := by apply Reel.sound; decide
    exact frame_ok (f:=.head) rfl (Reel.copies h _)
  | join a b i j => exact i.join j

def select (c : Digit → Tape) : Form :=
  feed (Reel.Dial.enclose Reel.Dial.enter (Reel.Dial.exit 4) [] []
    (Reel.Dial.table (Reel.Dial.prefixes c)))

theorem select_ok (w : Word) (c : Digit → Tape) :
    Sends (flat 36) (eval w (select c)) (flat 36) (c (phase (first w))) := by
  have h := Reel.Dial.enclose_ok (d:=35) rfl
    (Reel.Dial.post (Reel.Dial.prefixes c) (first w)) [] []
  rw [List.nil_append,List.append_nil] at h
  exact (feed_ok w _).thenRun h

end Rule30.ForwardLoom.Bobbin.Fifo.Quinary
