import Rule30.DoubleRelayBobbinTrackLocator
import Rule30.DoubleRelayBobbinTrackRetrySparseOnline

/-! A finite end-of-input automaton. A raw Weave cell can be ignored, or its single bit used to find the first high of a frame. Any acceptance is terminal. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

namespace End
open scoped List

/-- Skip a known number of raw Weave cells. Next, either continue
looking for the first high of this frame (recording the count of
leading source lows), or accept its last cell. -/
inductive Mode where
  | skip (search : Option Nat) (remaining : Nat)
  | dead
  deriving DecidableEq, Repr

def done := Mode.skip none 0

def head (n : Nat) := Mode.skip (some n) 0

/-- The total limit also bounds malformed streams. -/
structure Code where
  limit : Nat
  prelude : Nat
  next : Nat → Bool × Nat
  enough : 7≤limit
  small : prelude≤limit

namespace Code
variable (q : Code)

def start := Mode.skip (some 0) q.prelude

def step : Mode → Bool → Mode
  | .dead,_ => .dead
  | .skip z (r+1),_ => .skip z r
  | .skip none 0,_ => .dead
  | .skip (some z) 0,true => .skip (some (min (z+1) q.limit)) 7
  | .skip (some z) 0,false =>
    let r := q.next z
    .skip (if r.1 then none else some 0) (min r.2 q.limit)

def fit : Mode → Prop
  | .dead => True
  | .skip z r => z.getD 0≤q.limit ∧ r≤q.limit

theorem started : q.fit q.start := ⟨Nat.zero_le _,q.small⟩

theorem kept (s : Mode) (b : Bool) (h : q.fit s) : q.fit (q.step s b) := by
  match s with
  | .dead => trivial
  | .skip z (r+1) => rw [step];exact ⟨h.1,Nat.le_of_succ_le h.2⟩
  | .skip none 0 => trivial
  | .skip (some z) 0 =>
    cases b
    · simp only [step,fit]
      split <;> exact ⟨Nat.zero_le _,Nat.min_le_right ..⟩
    exact ⟨Nat.min_le_right ..,q.enough⟩

def run (s : Mode) (u : Word) := u.foldl q.step s

def accept (u : Word) := q.run q.start u=done

theorem append (s : Mode) (v w : Word) : q.run s (v++w)=q.run (q.run s v) w :=
  List.foldl_append

theorem bounded (u : Word) : q.fit (q.run q.start u) := by
  suffices ∀s,q.fit s → q.fit (q.run s u) from this _ q.started
  induction u with
  | nil => exact fun _ h => h
  | cons b u ih => exact fun s h => ih _ (q.kept s b h)

theorem dead (v : Word) : q.run .dead v=.dead := by
  induction v with
  | nil => rfl
  | cons b v ih => exact ih

theorem unique {u v : Word} (x : q.accept u) (y : q.accept v) (e : u <+: v) : u=v := by
  obtain ⟨r,rfl⟩ := e
  unfold accept at x y
  rw [append,x] at y
  cases r with
  | nil => simp
  | cons b r =>
    change q.run .dead r=done at y
    rw [dead] at y
    contradiction

theorem skipped (z : Option Nat) (v : Word) :
    q.run (.skip z v.length) v=.skip z 0 := by
  induction v with
  | nil => rfl
  | cons b v ih => rw [run,List.foldl_cons,List.length_cons,step];exact ih

theorem zeros (n z : Nat) (l : z+n≤q.limit) :
    q.run (head z) (Weave.input (Z n))=head (z+n) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Z,List.replicate_succ,Weave.input,List.flatMap_cons,append]
    have h : q.run (head z) (Weave.letter false)=head (z+1) := by
      change Mode.skip (some (min (z+1) q.limit)) 0=_
      rw [Nat.min_eq_left (by omega)]
      rfl
    rw [h,show z+(n+1)=z+1+n by omega]
    exact ih _ (by omega)

end Code
end End

end Rule30.DoubleRelay.Bobbin.Track.Solo
