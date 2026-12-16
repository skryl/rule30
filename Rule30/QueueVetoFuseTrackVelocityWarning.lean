import Rule30.QueueVetoFuseTrackVelocityTap

/-! The same obstruction applies at and after any Binary launch,
including arbitrary delays and any sufficiently shallow tap. A
ten-cell warning allows a gap growing almost as fast as the clock. -/
namespace Rule30.QueueVeto.FuseTrack.Velocity
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Flare (Base same bit)
open Queue.Fast (Clock)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
open TrackSignal
set_option maxRecDepth 8192
set_option Elab.async false

variable {c : Clock} {e : Encoding} {w v : Word} {j i t n k δ : Nat} {g b : Int}

theorem capacity (v : Word) : 2^v.length≤body v+1 := by
  induction v with
  | nil => decide
  | cons x v ih =>
    rw [List.length_cons,Nat.pow_succ,body]
    omega

/-- Covers every tap in the tape and tap j+1 even for empty input. -/
theorem tape (u : c.x=e.row w) (a : c.E+n=age j v) (l : c.P*n≤t)
    (d : i≤j+1 ∨ i≤j+v.length) (f : Near c i t g) (h : g≤b) :
    j≤rank c (e.start w) b 1 := by
  have p : Close 1 t g b := by
    unfold Close
    rw [Int.natCast_one,Int.one_mul]
    omega
  apply rankBound u (launched (i:=i) (r:=1) a l ?_) f p (Nat.le_refl _)
  rw [Nat.one_mul]
  rcases d with d|d
  · have y := Nat.pow_le_pow_right (by decide : 0<2) d
    rw [Nat.pow_succ] at y
    exact Nat.le_trans y (Nat.mul_le_mul_left _ (by omega))
  have y := Nat.pow_le_pow_right (by decide : 0<2) d
  rw [Nat.pow_add] at y
  exact Nat.le_trans y (Nat.mul_le_mul_left _ (by have := capacity v;omega))

theorem ten (u : c.x=e.row w) (a : c.E+n=age j Track.Timing.ten) (l : c.P*n≤t)
    (d : i≤j+1) (f : Near c i t g) (h : 513*(g-b)≤512*↑t) :
    j≤rank c (e.start w) b 513 := by
  have p : Close 513 t g b := by
    unfold Close
    rw [show ↑(513:Nat)=(513:Int) from rfl]
    omega
  apply rankBound u (launched (i:=i) (r:=513) a l ?_) f p (Nat.le_refl _)
  have y := Nat.pow_le_pow_right (by decide : 0<2) d
  rw [Nat.pow_succ] at y
  rw [Track.Timing.ten_body]
  omega

theorem echo (u : c.x=e.row w) (a : c.E+n=age j Track.Timing.ten)
    (f : Near c (j+1) (c.P*(n+West.delay j k)+δ) g)
    (h : 513*(g-b)≤512*↑(c.P*(n+West.delay j k)+δ:Nat)) :
    j≤rank c (e.start w) b 513 :=
  ten u a (by rw [Nat.mul_add];omega) (Nat.le_refl _) f h

end Rule30.QueueVeto.FuseTrack.Velocity
