import Rule30.DoubleRelayBobbinTrackLatchPort

/-! The same row has both a stationary selected alarm and a
recurring authenticated three-channel signal. The quantified
command is a preparation parameter, not a time found by the plate. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Port
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open HiddenTile.Ivy.Fifo (Word)
open TrackBeacon (clock)
open Quiet (position Locked)
open Quiet.Port (Loop)
open Solo
set_option Elab.async false

variable (P v : Word) (r : Nat → Nat) (k n : Nat)

theorem finite :
    let y := plate P v r k n
    (∀i<Gate.bound (time P v r k) n,y i=Quick.Seven.Library.Steer.wall 0 i) ∧
    (∀i>offset P v r k n,y i=false) := by
  constructor
  · cases h : armed P v r k
    · rw [plate,if_neg (by simp [h])]
      exact (Quiet.Dock.stopped ..).2
    rw [plate,if_pos h]
    exact (Quiet.Port.boundary ..).1
  intro i l
  have := Quiet.margin (k+20)
  have a := preserves P v r k n 0 (i-offset P v r k n) (by unfold position;omega)
  rw [run,run,Int.sub_add_cancel,Beam.row,Quiet.blank _ _ (by omega)] at a
  exact a

def ray := clock.tap (k+20+1)+offset P v r k n
def period (j : Nat) := 2^(j+24)

theorem cycle : Loop (plate P v r k n) (ray P v r k n-2) (period k) := by
  have l : Loop (plate P v r k n) (ray P v r k n) (2^(k+22)) := by
    intro i g
    unfold ray at g
    let j := i-offset P v r k n
    have u : clock.tap (k+20+1)≤j := by unfold j;omega
    have e (s : Nat) : Ruler.frame (plate P v r k n) s i=
        clock.row (Quiet.age 0 (Weave.input v)+s) j := by
      rw [Ruler.frame,clock.add,show clock.P=1 from rfl,Nat.one_mul,
        show i+↑s=j+↑s+offset P v r k n by unfold j;omega,
        preserves _ _ _ _ _ _ _ (by unfold position;omega)]
      rfl
    have d := clock.periodic (Quiet.age 0 (Weave.input v)) (k+22) 1 j
      (Int.lt_of_lt_of_le (clock.decrease (k+21)) u)
    rw [Nat.mul_one] at d
    have z := e 0
    rw [Ruler.origin,Nat.add_zero] at z
    exact (e _).trans (d.trans z.symm)
  rw [period,Nat.pow_succ,Nat.pow_succ 2 (k+22),
    show ray P v r k n-2=ray P v r k n-1-1 by omega]
  exact l.twice.twice

def channel (m j : Nat) :=
  let t := Beam.time P v r j
  Locked (plate P v r k n) t (position j t+offset P v r k n) m (period k)

def channels (m : Nat) :=
  channel P v r k n m k ∧ channel P v r k n m (k+10) ∧ channel P v r k n m (k+20)

theorem send {m j : Nat} (l : j≤k+20) (b : 4*m+6≤j) :
    channel P v r k n m j ↔ read P v r j=true := by
  let t := Beam.time P v r j
  have u : position (k+20) t≤position j t := by
    unfold position
    rcases Nat.eq_or_lt_of_le l with rfl|lt
    · omega
    have := clock.decreasing (show j+1<k+20+1 by omega)
    omega
  have h : Quiet.Beam (plate P v r k n) t (position j t+offset P v r k n)
      (read P v r j) (j+2) := by
    refine ⟨contacts P v r k n j l,fun i a d => ?_⟩
    have f := preserves P v r k n t (i-offset P v r k n) (by omega)
    rw [Int.sub_add_cancel] at f
    have g : Quiet.Beam (Beam.row v) t (position j t) (read P v r j) (j+2) :=
      Quiet.beam ..
    exact f.trans (g.2 _ (by omega) (by omega))
  exact ((cycle P v r k n).channels (by
      change ray P v r k n-2+↑t+2≤position j t+offset P v r k n
      unfold position ray at *
      omega)).trans (h.train m (by omega))

theorem paired {m : Nat} (l : 4*m+6≤k) :
    channels P v r k n m ↔ Welcome.seen (plate P v r k n) := by
  rw [channels,send _ _ _ _ _ (by omega) l,send _ _ _ _ _ (by omega) (by omega),
    send _ _ _ _ _ (by omega) (by omega),selected]
  rfl

variable {P v : Word} {H : Prop}

theorem sound (h : Emitter P v H) (u : Welcome.seen (plate P v r k n)) : H :=
  h.explicit.mp ⟨_,(physical_alarm ..).mp ((selected ..).mp u)⟩

theorem anywhere (h : Emitter P v H) (m low : Nat) :
    (∃j,low≤j ∧ 4*m+6≤j ∧ Welcome.seen (plate P v r j n) ∧ channels P v r j n m) ↔ H := by
  constructor
  · rintro ⟨j,_,_,e,_⟩
    exact sound r j n h e
  intro p
  obtain ⟨j,l,q,e⟩ := (Beam.acquired h r m low).mpr p
  have a := (selected P v r j n).mpr ((Beam.three _ _ _ q).mp ((Beam.link ..).mp e))
  exact ⟨j,l,q,a,(paired _ _ _ _ _ q).mpr a⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Port

namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Script
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Welcome (seen)
set_option Elab.async false
variable {m : Nat} (p : Bobbin.Script.Table m) (s : Bobbin.Script.State m)

theorem station (retry : Nat → Nat) (n size low : Nat) :
    (∃k,low≤k ∧ 4*size+6≤k ∧ seen (Port.plate P (word p s) retry k n) ∧
      Port.channels P (word p s) retry k n size) ↔ Halts (Two.step p) (Two.stopped p) s :=
  Port.anywhere retry n (correct p s) size low

end Rule30.DoubleRelay.Bobbin.Track.Latch.Script
