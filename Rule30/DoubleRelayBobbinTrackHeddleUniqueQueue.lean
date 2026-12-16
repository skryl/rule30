import Rule30.DoubleRelayBobbinTrackHeddleUniqueWave
import Rule30.CompassQueueFast
import Rule30.CompassQueueLaunch
import Rule30.Locality

/-! Every occupied ray of a nonempty queue, at its launch and at
every later tick, eventually lies beyond every bounded neighborhood
of a previously armed Heddle. The clock need not be dyadic, and
there is no restriction on the tape lengths. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Unique
open Rotor.Front.Pair.Compass.Queue.Flare (Base bit same)
open HiddenTile.Fir (view view_run)
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 1900

open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Pulse (Word)

/-- An initial age is allowed. The read can be delayed by any
number of ordinary ticks, including part of a strobe. -/
def available (c : Clock) (j : Nat) (w : Word) (t : Nat) :=
  c.P*launch j w≤c.P*c.E+t

def position (c : Clock) (r t : Nat) : Int := c.tap r+↑t

variable {c : Clock} {a j r t : Nat} {i : Int} {w : Word}

theorem tap (h : At c.x a i) (r : Nat) :
    i-↑a-↑(c.P*2^r:Nat)-8≤c.tap r :=
  wave h (Nat.mul_pos c.positive (Nat.two_pow_pos _)) (c.change r)

theorem top (v : w≠[]) : 2^(3*w.length)≤2*body w := by
  induction w with
  | nil => exact False.elim (v rfl)
  | cons b w ih =>
    by_cases z : w=[]
    · subst w
      cases b <;> decide
    have q := ih z
    rw [List.length_cons,Nat.mul_succ,Nat.pow_add,body,show 2^3=8 by rfl]
    omega

theorem occupied (v : w≠[]) (e : r<limit j w) : 2^r+2^j≤launch j w := by
  rw [formula,Nat.mul_add,Nat.mul_one]
  apply Nat.add_le_add_right
  have f := Nat.mul_le_mul_left (2^j) (top v)
  have b := Nat.pow_le_pow_right (n:=2) (by decide) (show r+1≤j+3*w.length from e)
  rw [Nat.pow_succ,Nat.pow_add] at b
  rw [Nat.mul_left_comm] at f
  omega

theorem head (j : Nat) (v : w≠[]) : 2^(j+1)+3*2^j≤launch j w := by
  have e : 5≤body w+1 := by
    cases w with
    | nil => contradiction
    | cons b w => rw [body];omega
  have z := Nat.mul_le_mul_left (2^j) e
  rw [formula,Nat.pow_succ]
  omega

theorem margin (h : At c.x a i) (e : available c j w t) {n : Nat}
    (l : 2^r+n≤launch j w) :
    i+↑(c.P*n:Nat)-↑(c.P*c.E:Nat)-↑a-8≤position c r t := by
  have u := tap h r
  have b := Nat.mul_le_mul_left c.P l
  rw [Nat.mul_add] at b
  unfold available at e
  unfold position
  omega

theorem allRays (h : At c.x a i) (e : available c j w t)
    (v : w≠[]) (l : r<limit j w) :
    i+↑(c.P*2^j:Nat)-↑(c.P*c.E:Nat)-↑a-8≤position c r t :=
  margin h e (occupied v l)

theorem command (h : At c.x a i) (e : available c j w t) (v : w≠[]) :
    i+3*↑(c.P*2^j:Nat)-↑(c.P*c.E:Nat)-↑a-8≤position c (j+1) t := by
  have z := margin h e (head j v)
  rwa [Nat.mul_left_comm c.P 3,Int.natCast_mul] at z

theorem escape (h : At c.x a i) (z : Int) :
    ∃J,∀j≥J,∀w : Word,w≠[] → ∀t,available c j w t →
      ∀r<limit j w,z<position c r t := by
  refine ⟨(z-i+↑(c.P*c.E:Nat)+↑a+8).toNat,?_⟩
  intro j g w v t e r l
  have m := allRays h e v l
  have s := Nat.lt_two_pow_self (n:=j)
  have f : 2^j≤c.P*2^j := Nat.le_mul_of_pos_left _ c.positive
  omega

theorem protectedSite (h : At c.x a i) (e : available c j w t) (v : w≠[])
    (y : Row) (edit : ∀k,run c.x t k≠y k → ∃r<limit j w,k=position c r t)
    (s : Nat) (z : Int)
    (l : z+↑s<i+↑(c.P*2^j:Nat)-↑(c.P*c.E:Nat)-↑a-8) :
    run c.x (t+s) z=run y s z := by
  rw [run_add]
  apply light_cone
  intro k _ b
  apply Classical.byContradiction
  intro g
  obtain ⟨r,u,m⟩ := edit k g
  have := allRays h e v u
  omega

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Unique
