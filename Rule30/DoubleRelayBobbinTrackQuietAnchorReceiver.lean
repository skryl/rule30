import Rule30.DoubleRelayBobbinTrackQuietAnchorOrder

/-! A sequential implementation. A round takes two consecutive
generation spans from the tail counter. There is no predicate on
the value of the diagnostic, even on an empty span. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor
open HiddenTile.Ivy
open Fifo (Word line)
open TrackBeacon (clock)
set_option Elab.async false

structure Receiver where
  count : Nat
  s : Hands

def fill (p : CTS.Program) (x : Row) (r : Nat) (q : Receiver) : Nat → Hands
  | 0 => q.s
  | n+1 =>
    let h := fill p x r q n
    let k := q.count+n
    advance p k h (ray x k (commandTime k h r))

def jump (p : CTS.Program) (x : Row) (r : Nat) (q : Receiver) : Receiver :=
  ⟨q.s.extent,fill p x r q (q.s.extent-q.count)⟩

def slot (loss : Nat → Nat) (j : Nat) := j+delay loss j

def receiver (p : CTS.Program) (m : Nat) (x : Row) (loss : Nat → Nat) : Nat → Receiver
  | 0 => ⟨0,⟨0,m⟩⟩
  | j+1 =>
    let r := slot loss j
    jump p x r (jump p x r (receiver p m x loss j))

def observe (p : CTS.Program) (m : Nat) (x : Row) (loss : Nat → Nat) (j : Nat) :=
  let q := receiver p m x loss j
  value x q.count q.s (slot loss j)

theorem increasing (loss : Nat → Nat) (j : Nat) : slot loss j < slot loss (j+1) := by
  rw [slot,slot,delay]
  omega

variable (p : CTS.Program) (w : Word)
local notation "X" => board w

def prepared (j : Nat) : Receiver :=
  let k := arrival p w j
  ⟨k,hands p w.length X k⟩

theorem filled (j r n : Nat) :
    fill p X r (prepared p w j) n=
      hands p w.length X (arrival p w j+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fill,ih,Nat.add_succ,hands]
    change advance _ _ _ (ray X (arrival p w j+n)
      (command p w.length X (arrival p w j+n) r))=_
    rw [reads];rfl

theorem jumped (j r : Nat) :
    jump p X r (prepared p w j)=prepared p w (j+1) := by
  rw [jump,filled,show (prepared p w j).s.extent=arrival p w (j+1) from rfl,
    show (prepared p w j).count=arrival p w j from rfl,
    Nat.add_sub_of_le (step p w j)]
  rfl

theorem online (loss : Nat → Nat) (j : Nat) :
    receiver p w.length X loss j=prepared p w (2*j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [receiver,ih,jumped,jumped,Nat.mul_succ]

theorem observed (loss : Nat → Nat) (j : Nat) :
    observe p w.length X loss j=pulse p w.length X j (slot loss j) := by
  rw [observe,online]
  rfl

theorem chronological (loss : Nat → Nat) (j : Nat) :
    date p w.length X j (slot loss j) < date p w.length X (j+1) (slot loss (j+1)) :=
  ordered p w j (increasing loss j)

theorem heard (c : Weave.Table) (w : Word) (loss : Nat → Nat) (j : Nat) :
    observe (Weave.program c) (Weave.input w).length (board (Weave.input w)) loss j =
      decide ((Weave.state c (false,w) j).2=[]) := by
  rw [observed,exact_x]

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor
