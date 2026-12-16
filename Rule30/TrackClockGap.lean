import Rule30.TrackClockMod

namespace Rule30.TrackClock

open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line config cursor)
open ForwardLoom.Spur
set_option Elab.async false

variable {p : CTS.Program} {w P : Word} {k i j t n a b : Nat}

/-- The actual sampling dates of the one-cell queue reader. -/
def strobes (p : CTS.Program) (w : Word) :=
  Walker.time p w.length ((code p).row w)

theorem increases (p : CTS.Program) (w : Word) (k : Nat) :
    strobes p w k < strobes p w (k+1) := Walker.later ..

def wait (p : CTS.Program) (k extent : Nat) (b : Bool) :=
    skip (3*k) b + 2^extent*body (production p (3*k) b) + 21*2^(3*k)

theorem difference (p : CTS.Program) (m : Nat) (x : Row) (k : Nat) :
    gap (Walker.time p m x) k=(panel p).P*
      wait p k (Walker.hands p m x k).extent (Walker.signal p m x k) := by
  rw [gap,Walker.time,Walker.time,←Nat.mul_sub,margin,Walker.hands,Walker.advance]
  dsimp only
  unfold Walker.signal wait
  apply congrArg (Nat.mul (panel p).P)
  omega

theorem launchGap (e : line p w k≠[]) :
    gap (strobes p w) k=(panel p).P*
      wait p k (limit (3*k) (line p w k)) (heads p w k) := by
  rw [strobes,difference,Walker.true_bit _ _ _ e,(Walker.follows _ _ _ e).2]


theorem miss (p : CTS.Program) (k e : Nat) :
    ¬accepts (wait p k e false) := by
  have := eight k
  rw [wait,headSkip,production,if_neg (by decide),body,Nat.mul_zero]
  unfold accepts
  omega

theorem modHigh (p : CTS.Program) (k : Nat) (v : Word) :
    wait p k (limit (3*k) v) true %7 =
      (1+body (p.rules (phase p (3*k))))%7 := by
  rw [wait,skip,if_pos rfl,production,if_pos rfl,limit,←Nat.mul_add]
  rw [Nat.add_mod,Nat.add_mod (2^(3*k)),Nat.mul_mod (2^(3*(k+v.length))),eight,eight]
  omega

theorem realHigh (e : line p w k≠[]) (a : accepts (gap (strobes p w) k)) :
    High (CTS.initial p w) k := by
  rw [launchGap e,panelScale] at a
  change (line p w k).head?=some true
  obtain ⟨b,v,h⟩ := List.exists_cons_of_ne_nil e
  rw [heads,h] at a
  cases b
  · exact False.elim (miss _ _ _ a)
  rw [h];rfl


end Rule30.TrackClock
