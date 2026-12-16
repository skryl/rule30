import Rule30.DoubleRelayBobbinTrackAlign

/-! Re-run the Walker on the aligned header. Only the elapsed clock
and the extent start at the queue's original values. Neither starts at
a value computed from the padded block as a queue word. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Align
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Spur
open Rotor.Front.Pair.Compass
open Queue (panel data launch)
open TrackOrigin (board)
open TrackTriplet (init moment samples)
open Latch (table)
open Ruler (frame)
set_option Elab.async false

variable {p : CTS.Program} {P u v w : Word} {H : Prop} {a b c i j k n : Nat}

open Walker (Hands advance)

def placed (p : CTS.Program) (u : Word) := Ruler.frame (input p u) (age p u)

def hand (p : CTS.Program) (m : Nat) (q : Queue.Panel) (x : Row) : Nat → Hands
  | 0 => ⟨0,3*m⟩
  | k+1 =>
    let s := hand p m q x k
    advance p k s (TrackOrigin.sample q x k s)

abbrev old (p : CTS.Program) (u : Word) (i : Nat) :=
  Walker.hands p u.length ((Queue.code p).row u) i
abbrev cursor (p : CTS.Program) (u : Word) (i : Nat) :=
  hand p u.length (board p (pack u)) (placed p u) i

theorem read (h : line p u i≠[]) :
    TrackOrigin.sample (board p (pack u)) (placed p u) i (old p u i)=heads p u i := by
  have e := (Walker.follows p u i h).1
  rw [placed,installed,TrackOrigin.sample,Queue.Panel.deck,Queue.Panel.clock,
    ←Nat.add_assoc,old,e]
  apply Bool.eq_iff_iff.mpr
  rw [Queue.Lamp.head,heads]
  cases line p u i with
  | nil => simp
  | cons b t => simp

theorem agrees (h : line p u i≠[]) : cursor p u i=old p u i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have z : line p u i≠[] := by
      intro g
      apply h
      rw [HiddenTile.Ivy.Fifo.tick,g]
      rfl
    unfold cursor old at *
    have f := read z
    unfold old at f
    rw [hand,Walker.hands,ih z,f]
    have g := Walker.true_bit p u i z
    unfold Walker.signal at g
    rw [g]

def date (p : CTS.Program) (u : Word) (i : Nat) :=
  age p u+(board p (pack u)).P*((cursor p u i).elapsed+Queue.skip (3*i) false)

def ray (p : CTS.Program) (u : Word) (i : Nat) := (board p (pack u)).tap (3*i+1)

def bit (p : CTS.Program) (u : Word) (i : Nat) :=
  run (input p u) (date p u i) (ray p u i+↑(date p u i))

theorem genuine (h : line p u i≠[]) : bit p u i=heads p u i := by
  change Ruler.frame (input p u) (date p u i) (ray p u i)=_
  rw [date,Ruler.add]
  change TrackOrigin.sample (board p (pack u)) (placed p u) i (cursor p u i)=_
  rw [agrees h,read h]

theorem time (h : line p u i≠[]) :
    date p u i=age p u+factor u*TrackClock.strobes p u i := by
  rw [date,agrees h,scale,Nat.mul_assoc]
  rfl

theorem grows (h : ∀k,line p u k≠[]) (i : Nat) :
    date p u i<date p u (i+1) := by
  rw [time (h _),time (h _)]
  exact Nat.add_lt_add_left
    (Nat.mul_lt_mul_of_pos_left (TrackClock.increases _ _ _) (Nat.two_pow_pos _)) _

end Rule30.DoubleRelay.Bobbin.Track.Align
