import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldGuard

/-! An invariant for every sensor state at every observation, including
pulses which do not meet their partner. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
open Two.Residue (Machine)
open Balanced (beat)
open Flow.Paths (Point tap)
open Dwell (Supported)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

def Interior (a : Nat) (p : Point) : Prop :=
  ∃ r b, p=Flow.Paths.join (beat 3 r b) Dwell.pin ∧ b≤14*r+a

def AtGate (d i : Nat) (p : Point) : Prop :=
  ∃ r b j, p=Flow.Paths.join (beat 3 r b) GuardRun.gate ∧
    b+load d*j=14*r+load d*i

def Area (d i : Nat) (u : State) : Prop :=
  match u.mode with
  | .scan => AtGate d i u.pos
  | .send _ => True
  | _ => Interior (load d*i) u.pos

def Quiet (p : Point) := ∃ r b, p=beat 3 r b ∧ b≤14*r

theorem quietWall (r : Nat) : Quiet (Flash.wall r 0) := ⟨r,14*r,rfl,Nat.le_refl _⟩
theorem quietPart (d r k : Nat) : Quiet (part d r k) :=
  ⟨r,_,rfl,Nat.sub_le _ _⟩

theorem quietTable (d : Nat) (s z : Bool) (m : Mode) (h : m≠.scan) :
    (table d s z m).1≠.scan ∧ Quiet (table d s z m).2 := by
  cases m with
  | scan => contradiction
  | read i =>
    cases z with
    | true => exact ⟨by simp [table],quietPart ..⟩
    | false =>
      simp only [table,Bool.false_eq_true,ite_false]
      split <;> exact ⟨by simp,quietWall _⟩
  | wait i =>
    cases z <;> exact ⟨by simp [table],quietPart ..⟩
  | send i => exact ⟨by simp [table],quietPart ..⟩

variable {i a r b d : Nat} {x : Row} {p q : Point} {u : State}

theorem inside (h : Interior a p) (e : Quiet q) : Interior a (Flow.Paths.join p q) := by
  obtain ⟨r,b,rfl,g⟩ := h
  obtain ⟨t,z,rfl,j⟩ := e
  refine ⟨r+t,b+z,?_,by omega⟩
  rw [slide _ Dwell.pin,Balanced.sum]

theorem interiorStep (h : Interior (load d*i) p) (m : Mode) (e : m≠.scan) (s : Bool) :
    Area d i (step x d s ⟨m,p⟩) := by
  obtain ⟨j,g⟩ := quietTable d s (sense x ⟨m,p⟩) m e
  have l := inside h g
  dsimp only [step,Area]
  split <;> first | exact l | trivial | contradiction

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
