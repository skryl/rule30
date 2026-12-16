import Rule30.TrackFlagGuard

/-! Slow the external reader by a fixed power of two chosen once at
installation. The actual Rule 30 initial condition is unchanged.
At every visit, every nonnegative initial site reappears on its ray. -/
namespace Rule30.TrackFlag.Mount
open TrackBeacon
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open DoubleRelay.Bobbin
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 1500000

variable (a : Mount)

def frozen : Clock where
  x := a.x
  P := a.stride*2^(3*(a.d+1))
  E := 0
  d := a.device.d
  B := fun j => a.device.B (3*(a.d+1)+j)
  H := a.device.fixed (2^(3*(a.d+1)))
  L := by
    intro j
    rw [Nat.mul_assoc,←Nat.pow_add]
    exact a.device.L _

theorem bound (h : Nat) : a.device.tap h+↑h≤↑a.d := by
  induction h with
  | zero => simpa using a.upper 0
  | succ h ih =>
    have := a.device.decrease h
    omega

theorem replica (m : Nat) (i : Int) (h : 0≤i) : a.frozen.row m i=a.x i := by
  have e := a.bound (3*(a.d+1))
  have p := a.device.periodic 0 (3*(a.d+1)) m i (by omega)
  rw [Nat.zero_add,a.device.zero] at p
  change frame a.x (a.stride*2^(3*(a.d+1))*m) i=a.x i
  rw [Nat.mul_assoc]
  exact p

def launchAt (P w : Word) := a.frozen.P*age a.frozen 0 P (Weave.input w)

def track (P w : Word) (k t : Nat) :=
  ∃r Q n,Visit a.frozen (board a.frozen P w) k r Q n ∧ t=a.launchAt P w+r

variable {a} {P w : Word} {k t : Nat}

theorem action (v : a.track P w k t) :
    t=a.frozen.P*age a.frozen k P (queue P w k) ∧
    Valid P w k ∧ frame a.x t=a.frozen.row (age a.frozen k P (queue P w k)) := by
  obtain ⟨r,Q,n,v,rfl⟩ := v
  obtain ⟨j,_,_,_,e⟩ := launch v
  refine ⟨e,j,?_⟩
  rw [launchAt,e]
  rfl

theorem restored (v : a.track P w k t) (i : Int) (g : 0≤i) :
    run a.x t (i+↑t)=a.x i := by
  change frame a.x t i=_
  rw [(action v).2.2,replica _ _ _ g]

theorem command (v : a.track P w k t) :
    head a.frozen (frame a.x t) k=tip (queue P w k) := by
  rw [(action v).2.2,bit _ _ _ _ (guarded ..)]

theorem sent (v : a.track P w k t) :
    run a.x t (pin a.frozen k 0+↑t)=false ↔ Last P w k := by
  change frame a.x t (pin a.frozen k 0)=false ↔ _
  rw [(action v).2.2,←Bool.not_eq_true,alive,Classical.not_not]
  exact ⟨fun e => ⟨(action v).2.1,e⟩,fun h => h.2⟩

theorem witnessed (v : Valid P w k) (a : Mount) : ∃t,a.track P w k t := by
  obtain ⟨r,n,u⟩ := reaches (q:=a.frozen) v
  exact ⟨_,r,P,n,u,rfl⟩

end Rule30.TrackFlag.Mount
