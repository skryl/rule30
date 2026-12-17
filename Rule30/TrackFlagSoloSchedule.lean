import Rule30.TrackFlagRegistersDuo
import Rule30.TrackPairReadSingleClock

/-! The side exponent selects one of three western alignments.
It is constant throughout a raw square, changes by at most one
on each step, and eventually takes every prescribed residue. -/
namespace Rule30.TrackPairRead.Solo
open Rotor.Front.Pair.Compass
open TrackFlag.Walk (edge epoch within growth spacious)
open TrackFlag.Walk.Feed (valid date period)
open TrackFlag.Glide (P pos)
set_option Elab.async false
set_option maxHeartbeats 2300000

def phase (e : Nat) := 2-TrackFlag.Slate.order e%4
def span (e : Nat) := 6*(e+1)+2*phase e
def depth (e : Nat) := 2*span e
def ray (e : Nat) : Int := -2-↑(depth e)
def finish (p : CTS.Program) (e : Nat) := date p e+span e
def jump (e : Nat) := depth (e+1)-depth e

theorem small (e : Nat) : phase e<3 := by unfold phase;omega

theorem logStep {x y : Nat} (a : x≤y) (b : y≤x+1) :
    x.log2≤y.log2 ∧ y.log2≤x.log2+1 := by
  refine ⟨Short.ascending a,?_⟩
  by_cases h : y=0
  · rw [h,Nat.log2_zero];omega
  have d := Nat.lt_log2_self (n:=x)
  have m : y.log2<x.log2+1+1 := (Nat.log2_lt h).mpr (by rw [Nat.pow_succ];omega)
  omega

theorem orderStep (e : Nat) : TrackFlag.Slate.order e≤TrackFlag.Slate.order (e+1) ∧ TrackFlag.Slate.order (e+1)≤TrackFlag.Slate.order e+1 := by
  have d := logStep (x:=e) (y:=e+1) (by omega) (by omega)
  have h := logStep (x:=e.log2/16) (y:=(e+1).log2/16) (by omega) (by omega)
  unfold TrackFlag.Slate.order
  omega

theorem distance (e : Nat) :
    8≤jump e ∧ jump e≤20 ∧ depth e+jump e=depth (e+1) := by
  have := orderStep e
  unfold jump depth span phase
  omega

theorem room (p : CTS.Program) (e : Nat) :
    edge p e+10<date p e ∧
      finish p e+depth (e+1)+TrackFlag.Glide.Raw.gap p+100<edge p (e+1) := by
  have := period p e
  have := spacious p e
  have := TrackFlag.Glide.Raw.margin p
  have := small e
  have := small (e+1)
  have g : P p≤edge p e := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  rw [growth,finish,depth,span,span]
  omega

theorem big {p : CTS.Program} {e : Nat} (g : valid p e) : 32≤e := by
  have a : 5≤e.log2 := by unfold valid TrackFlag.Slate.enabled at g;omega
  exact (Nat.le_log2 (TrackFlag.Slate.alive g)).mp a

end Rule30.TrackPairRead.Solo
