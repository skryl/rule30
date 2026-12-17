import Rule30.TrackFlagRegistersDuo
import Rule30.TrackPairReadSingleClock

/-! Fixed alignment for both complete eight-phase interpreters.
Every epoch spends exactly twelve pauses. The common seven-bit
header prefix selects the required opening phase. -/
namespace Rule30.TrackPairRead.Solo
open Rotor.Front.Pair.Compass
open TrackFlag.Walk (edge epoch within growth spacious)
open TrackFlag.Walk.Feed (valid date period)
open TrackFlag.Glide (P pos)
set_option Elab.async false
set_option maxHeartbeats 2300000

def span (e : Nat) := 6*(e+1)+2
def depth (e : Nat) := 2*span e
def ray (e : Nat) : Int := -2-↑(depth e)
def finish (p : CTS.Program) (e : Nat) := date p e+span e
def jump (_e : Nat) := 12

theorem distance (e : Nat) :
    8≤jump e ∧ jump e≤20 ∧ depth e+jump e=depth (e+1) := by
  unfold jump depth span
  omega

theorem room (p : CTS.Program) (e : Nat) :
    edge p e+10<date p e ∧
      finish p e+depth (e+1)+TrackFlag.Glide.Raw.gap p+100<edge p (e+1) := by
  have := period p e
  have := spacious p e
  have := TrackFlag.Glide.Raw.margin p
  have g : P p≤edge p e := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  rw [growth,finish,depth,span,span]
  omega

theorem big {p : CTS.Program} {e : Nat} (g : valid p e) : 32≤e := by
  have a : 5≤e.log2 := by unfold valid TrackFlag.Slate.enabled at g;omega
  exact (Nat.le_log2 (TrackFlag.Slate.alive g)).mp a

end Rule30.TrackPairRead.Solo
