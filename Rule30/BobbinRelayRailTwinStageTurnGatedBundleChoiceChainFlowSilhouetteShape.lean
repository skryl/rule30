import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSilhouetteLap

/-! A single rigid shape, the same for every program. Its half-line and its point seven sites farther east move together. The pulse count translates the schedule. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Silhouette

open Paths (Point tap)

variable {u : Program} {j k : Nat}

/-- Use additional complete periods to avoid asking for a negative time. -/
def startTime (u : Program) (j k i : Nat) := 15*i*(hitTime u j k-1)
def tip (u : Program) (j k i t : Nat) : Int :=
  ↑(ray u j (startTime u j k i+t))-↑(15*i*distance u k : Nat)
def right (u : Program) (j k i t : Nat) : Int := ↑t+407-tip u j k i t

def bit (u : Program) (j k i : Nat) (p : Point) :=
  decide (tip u j k i p.1<↑p.2 ∨ tip u j k i p.1=↑p.2+6)

theorem rigid (u : Program) (j k i : Nat) (p : Point) :
    bit u j k i p=true ↔
      let x : Int := ↑p.1+408-↑p.2
      x≤right u j k i p.1 ∨ x=right u j k i p.1+7 := by
  dsimp only [bit,right]
  rw [decide_eq_true_eq]
  omega

theorem moves (u : Program) (j k i t : Nat) :
    tip u j k i t+1≤tip u j k i (t+1) ∧ tip u j k i (t+1)≤tip u j k i t+2 := by
  have := motion u j (startTime u j k i+t)
  rw [tip,tip,←Nat.add_assoc]
  omega

theorem west (u : Program) (j k i t : Nat) :
    right u j k i (t+1)=right u j k i t ∨ right u j k i (t+1)=right u j k i t-1 := by
  have := moves u j k i t
  unfold right
  omega

theorem increasing (u : Program) (j k i : Nat) {a b : Nat} (l : a<b) :
    tip u j k i a < tip u j k i b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have := moves u j k i b
    by_cases e : a=b
    · subst a;omega
    have v := ih (by omega)
    omega

theorem deferred (h : Lap u j k) (i t : Nat) :
    tip u j k i (t+15*i)=↑(ray u j t) := by
  have d := h.delay
  have a : startTime u j k i+15*i=15*i*hitTime u j k := by
    rw [startTime,←Nat.mul_succ,show (hitTime u j k-1).succ=hitTime u j k by omega]
  rw [tip,show startTime u j k i+(t+15*i)=15*i*hitTime u j k+t by omega,h.multiple]
  omega

theorem phaseShift (h : Lap u j k) (i t : Nat) :
    right u j k i (t+15*i)=right u j k 0 t+15*↑i := by
  rw [right,right,deferred h,tip]
  simp [startTime];omega

theorem nextLap (h : Lap u j k) (i t : Nat) :
    tip u j k i (hitTime u j k+t)=↑(distance u k)+tip u j k i t := by
  rw [tip,tip,show startTime u j k i+(hitTime u j k+t)=
    hitTime u j k+(startTime u j k i+t) by omega,h.track]
  omega

theorem periodic (h : Lap u j k) (i t : Nat) :
    right u j k i (hitTime u j k+t+1)-right u j k i (hitTime u j k+t)=
      right u j k i (t+1)-right u j k i t := by
  unfold right
  rw [Nat.add_assoc,nextLap h,nextLap h]
  omega

end Silhouette

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
