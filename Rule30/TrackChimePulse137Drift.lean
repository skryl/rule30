import Rule30.TrackChimePulse137Follow

namespace Rule30.TrackChime.Pulse137
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Weave (Machine State)
open Rally (sel spread)
open FanIn (pop Spike)

/-! After population stops dropping the signed width defect
contracts by a factor of two up to rounding. The only possible
fixed defects reduce to constant or alternating phase. -/

def skew (v : Word) : Int := ↑v.length-↑(2*(pop v*lead v))
def bias (p : Bool) (v : Word) : Int :=
  if skew v=0 then ↑(lead v)-(if p then 137 else 0)
  else 3*↑(lead v)-(if p then 137 else 274)

theorem drift (p : Bool) (v : Word) (e : pop (M.turn (p,v)).2=pop v) (l : 0<pop v) :
    2*skew (M.turn (p,v)).2=skew v+↑(v.length%2 : Nat) := by
  have q := (account p v).2.2
  rw [e] at q
  have t := congrArg (fun z => pop v*z) (leading p v e l)
  dsimp only at t
  rw [Nat.mul_add,Nat.mul_left_comm] at t
  rw [skew,skew,e]
  cases p <;> simp only [Bool.false_eq_true,if_false,if_true,Nat.mul_zero,
    Nat.mul_comm _ 137] at q t <;> omega

theorem rest (p : Bool) (v : Word) (e : pop (M.turn (p,v)).2=pop v) (l : 0<pop v)
    (h : EmptyLane v) :
    (skew (M.turn (p,v)).2).natAbs<(skew v).natAbs ∨
    ((skew (M.turn (p,v)).2).natAbs=(skew v).natAbs ∧
      (bias (M.turn (p,v)).1 (M.turn (p,v)).2).natAbs<(bias p v).natAbs) := by
  have q := drift p v e l
  have t := leading p v e l
  have g : lead v%137≠0 := fun u => h _ u (first_set v l)
  have g0 : lead v≠0 := fun q => g (by rw [q])
  have g1 : lead v≠137 := fun q => g (by rw [q])
  clear g
  have r : skew v=0 ∨ skew v=1 ∨ (skew (M.turn (p,v)).2).natAbs<(skew v).natAbs :=
    by omega
  rcases r with a|a|a
  · have z : v.length%2≠1 := by unfold skew at a;omega
    have w : skew (M.turn (p,v)).2=0 := by omega
    right
    refine ⟨by omega,?_⟩
    rw [bias,bias,if_pos w,if_pos a,(account p v).1,decide_eq_false z]
    cases p <;> simp only [Bool.xor_false,Bool.false_eq_true,if_false,if_true] at t ⊢ <;> omega
  · have z : v.length%2=1 := by unfold skew at a;omega
    have w : skew (M.turn (p,v)).2=1 := by omega
    right
    refine ⟨by omega,?_⟩
    rw [bias,bias,if_neg (by omega : skew (M.turn (p,v)).2≠0),if_neg (by omega : skew v≠0),
      (account p v).1,decide_eq_true z]
    cases p <;> simp only [Bool.xor_true,Bool.not_false,Bool.not_true,Bool.false_eq_true,
      if_false,if_true] at t ⊢ <;> omega
  exact Or.inl a

end Rule30.TrackChime.Pulse137
