import Rule30.DoubleRelayBobbinTrackPostRailWall
import Rule30.DoubleRelayBobbinTrackLatchDuoResult

/-! On the phase-two high of a tuned Duo clock, the odd part of
every replay delay is at least three. Even a post at two thirds
of the departure coordinate cannot receive a clean packet. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Rail
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Latch (Emitter)
open Latch.Duo (samples Tuned)
open Latch.Duo.East (gate row stepSize tick)
open Latch.Duo.East.Blank (early launch anchor)
set_option Elab.async false
set_option maxHeartbeats 750000

variable {P v : Word} {i : Nat} {H : Prop}

theorem residue (t : Tuned P) (v : Word) (i : Nat) : stepSize P v i%7=1 := by
  rw [stepSize,Latch.Duo.East.period t,←Nat.pow_add,Latch.Duo.size,
    show 24*v.length+1+(384*P.length+476)+3*i=3*(8*v.length+128*P.length+159+i) by omega]
  exact TrackClock.eight _

theorem dyadic (t : Tuned P) (v : Word) (r : Nat) : span (gate P v) r%7≠6 := by
  have h (m : Nat) : 2^m%7≠6 := by
    rw [show m=3*(m/3)+m%3 by omega,Nat.pow_add,Nat.mul_mod,TrackClock.eight]
    rcases (show m%3=0 ∨ m%3=1 ∨ m%3=2 by omega) with e|e|e <;> rw [e] <;> decide
  rw [span,Latch.Duo.East.period t,←Nat.pow_add]
  exact h _

theorem odd (t : Tuned P) (hi : samples P v true i=true) (b : tick P v i%7=2)
    (d n r m : Nat) (e : launch P v i d n=early P v i+span (gate P v) r*(2*m+1)) :
    1≤m := by
  have a := (Latch.Duo.East.Blank.residues t v i d n).2
  have z := Latch.Duo.East.Blank.phase P v i
  rw [hi,if_pos rfl] at z
  by_cases k : m=0
  · rw [e,z,b,k,Nat.mul_zero,Nat.zero_add,Nat.mul_one] at a
    have := dyadic t v r
    have := residue t v i
    omega
  omega

theorem distant (t : Tuned P) (h : Emitter P v H) (hi : samples P v true i=true)
    (b : tick P v i%7=2) (d n j : Nat)
    (p : Clear (run (row P v) (launch P v i d n)) (anchor P v i d n) j) :
    2*↑(launch P v i d n-early P v i : Nat)<3*(anchor P v i d n-↑j) ∧
    4*↑(stepSize P v i)+2<anchor P v i d n-↑j := by
  obtain ⟨r,m,e,s,_,g⟩ := slot h d n hi
  have l := odd t hi b d n r m e
  have f := g j p
  have y := Nat.mul_le_mul_left (span (gate P v) r) (show 2≤2*m by omega)
  have w := radius (gate P v) r
  rw [show (gate P v).e.site=0 from rfl] at w
  have c := (s j).mp p
  have z := Latch.Duo.East.Blank.phase P v i
  rw [hi,if_pos rfl] at z
  rw [Nat.mul_add,Nat.mul_one] at e
  omega

end Rule30.DoubleRelay.Bobbin.Track.Post.Rail
