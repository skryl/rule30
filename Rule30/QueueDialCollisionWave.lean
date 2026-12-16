import Rule30.QueueDialCollisionReport

/-! Calibrate a real rank once, on the hypothetical singleton zero.
All other head symbols arise by further ordinary evolution. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Collision
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Flare.Focus.Path (state live plus)
open Binary (age elapsed)
open Tower.Sentry.Canal hiding first
open Repetition
set_option maxRecDepth 4096

open Copper.Dart (Ray)

def calibrated (c : Ray) (t : Nat) : Row :=
  if frame c.x t 0 then Copper.flip c.x 0 else c.x

theorem upper (c : Ray) (t : Nat) (i : Int) (l : 0<i) : calibrated c t i=c.x i := by
  rw [calibrated];split <;> simp [Copper.flip,show i≠0 by omega]

theorem zero (c : Ray) (t : Nat) : frame (calibrated c t) t 0=false := by
  rw [calibrated]
  split
  · rename_i h
    have a : Rightmost (Copper.flip c.x 0) c.x 0 := by
      refine ⟨by simp [Copper.flip],fun i l => ?_⟩
      rw [Copper.flip,if_neg (by omega)]
    exact (Bool.eq_not_of_ne (Ruler.front a t).1).trans (by rw [h];rfl)
  exact Bool.eq_false_iff.mpr ‹_›

theorem liveBit (c : Ray) (t n : Nat) :
    frame (calibrated c t) (t+c.period*n) 0=decide (n%2=1) := by
  induction n with
  | zero => simpa using zero c t
  | succ n ih =>
    let y := calibrated c t
    have g : Rightmost (frame y c.period) y 0 := Copper.GuardMeet.transfer c.flip (upper c t)
    have h := Ruler.front g (t+c.period*n)
    rw [←Ruler.add,Nat.add_comm c.period] at h
    rw [Nat.mul_succ,←Nat.add_assoc,Bool.eq_not_of_ne h.1,ih]
    by_cases f : n%2=1
    · rw [decide_eq_true f,decide_eq_false (by omega)];rfl
    rw [decide_eq_false f,decide_eq_true (by omega)];rfl

theorem readHead (c : Ray) (p t k : Nat) (r : c.period=p*2^(k+1))
    (b : Bool) (v : Word) :
    frame (calibrated c t) (t+p*(age k (b::v)-7*2^k)) 0=b := by
  have f : age k (b::v)=7*2^k+2^(k+1)*(b.toNat+2*Binary.body v) := by
    rw [Copper.GuardMarch.phase,show 3+b.toNat+2*Binary.body v=3+(b.toNat+2*Binary.body v) by omega,
      Nat.mul_add _ 3];omega
  rw [f,Nat.add_sub_cancel_left,←Nat.mul_assoc,←r,liveBit]
  cases b <;> simp [Bool.toNat] <;> omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Collision
