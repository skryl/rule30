import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldArea

/-! The only motion that approaches the boundary is a guard stride.
Each such stride spends one entire unit of the remaining distance. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
open Two.Residue (Machine)
open Balanced (beat)
open Flow.Paths (Point tap)
open Dwell (Supported)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

variable {i d : Nat} {x : Row} {p : Point} {M : Machine}

theorem up : Flow.Paths.join GuardRun.gate beginRead=Flow.Paths.join (Flash.wall 2 0) Dwell.pin := by
  rw [Flash.wall,Spine.formula]
  simp only [Flow.Paths.join,GuardRun.gate,beginRead,Dwell.pin,Prod.mk.injEq]

theorem scanLive (x : Row) (s : Bool) (d : Nat) (u : Point)
    (g : GuardRun.guard x (Flow.Paths.join u GuardRun.gate)=(true,true)) :
    step x d s ⟨.scan,Flow.Paths.join u GuardRun.gate⟩ =
    ⟨.scan,Flow.Paths.join (Flow.Paths.join u (out d s)) GuardRun.gate⟩ := by
  simp only [step,sense,g,beq_self_eq_true,Bool.not_true,table,Bool.false_eq_true,
    ite_false,slide _ GuardRun.gate]

theorem scanSpent (x : Row) (s : Bool) (d : Nat) (u : Point)
    (g : GuardRun.guard x (Flow.Paths.join u GuardRun.gate)≠(true,true)) :
    step x d s ⟨.scan,Flow.Paths.join u GuardRun.gate⟩ =
    ⟨.read 0,Flow.Paths.join (Flow.Paths.join u (Flash.wall 2 0)) Dwell.pin⟩ := by
  have w := beq_eq_false_iff_ne.mpr g
  simp only [step,sense,w,Bool.not_false,table,ite_true,Balanced.associating,up]

theorem scanStep (f : Port x M i) (a : AtGate M.d i p) (s : Bool) :
    Area M.d i (step x M.d s ⟨.scan,p⟩) := by
  obtain ⟨r,b,j,rfl,g⟩ := a
  have y := guard f r (show b≤14*r+load M.d*i by omega)
  cases j with
  | zero =>
    have h : ¬b<14*r+load M.d*i := by rw [Nat.mul_zero] at g;omega
    rw [scanSpent x s _ _ (mt y.mp h),Flash.wall,Balanced.sum]
    exact ⟨_,_,rfl,by omega⟩
  | succ j =>
    rw [Nat.mul_succ] at g
    have w : 0<load M.d := by have := size M.pos;omega
    have h : b<14*r+load M.d*i := by omega
    rw [scanLive x s _ _ (y.mpr h),out,Flash.wall,Balanced.sum]
    exact ⟨_,_,j,rfl,by omega⟩

theorem progress (f : Port x M i) (u : State) (a : Area M.d i u) (s : Bool) :
    Area M.d i (step x M.d s u) := by
  obtain ⟨m,p⟩ := u
  cases m with
  | scan => exact scanStep f a s
  | read j => exact interiorStep a (.read j) (by simp) s
  | wait j => exact interiorStep a (.wait j) (by simp) s
  | send j => trivial

def sample (M : Machine) (a : Nat) (u : State) : Bool :=
  match u.mode with
  | .scan => !(pair M a u.pos == (true,true))
  | .send _ => false
  | _ => read M a u.pos

theorem equal (f : Port x M i) (e : i%M.d=0) (u : State) (a : Area M.d i u) :
    sense x u=sample M (load M.d*i) u := by
  obtain ⟨m,p⟩ := u
  cases m with
  | scan =>
    obtain ⟨r,b,j,rfl,g⟩ := a
    simp only [sense,sample,guardEq f e (show b≤14*r+load M.d*i by omega)]
  | read j | wait j =>
    obtain ⟨r,b,rfl,h⟩ := a
    exact pinEq f e h
  | send j => rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
