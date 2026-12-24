import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldWindow
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldExamples

/-! One later placement preserves any fixed spatial and temporal phase grid.
The same placement copies all visits after launch, including the halt. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
open Two.Residue (Machine)
open Balanced (beat)
open Flow.Paths (Point tap)
open Dwell (Supported)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

variable {M : Machine} {x y : Row} {i j k n d m l : Nat} {p : Point}

/-- The time and east-moving ray residues also determine the physical
site modulo m. -/
def phaseAt (m : Nat) (p : Point) := (p.1%m,p.2%m)

theorem preserve (m d n : Nat) (p : Point) :
    phaseAt m (Flow.Paths.join p (shiftBy d (m*n))) = phaseAt m p := by
  simp only [phaseAt,Flow.Paths.join,shiftBy,distance,Spine.formula,Nat.mul_zero,Nat.add_zero]
  rw [Nat.mul_left_comm (period d) m,Nat.mul_left_comm (123360*3) m,
    Nat.mul_left_comm (181116*3) m,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]

theorem grid (M : Machine) (i t : Nat) (h : 0<m) :
    ∃n,enoughStock M.d i (m*n) ∧ t < (shiftBy M.d (m*n)).1 := by
  let n := load M.d*i+t+1
  have v : n≤m*n := Nat.le_mul_of_pos_left _ h
  have w : m*n≤distance M.d (m*n) := Nat.le_mul_of_pos_left _ (size M.pos).2.2.2.1
  refine ⟨n,?_,?_⟩
  · unfold enoughStock
    unfold n at *
    omega
  · rw [shiftBy,Spine.formula]
    dsimp only
    unfold n at *
    omega

theorem allLater (f : Port x M i) (g : Port y M j) (s : Supported M)
    (a : i%M.d=0) (e : j%M.d=0) (w : enoughStock M.d i n) (h : k≤i)
    (v : Visit x M.d l p) (u : 0<l) :
    k≤p.1 ∧ window x k p=window y k (Flow.Paths.join p (shiftBy M.d n)) := by
  obtain ⟨r,b,j',rfl,t,_,z,c⟩ := late f s v
  have d := Nat.le_trans h (c u)
  have y₁ := Nat.mul_le_mul_right k (room M.pos)
  have y₂ := Nat.mul_le_mul_left (load M.d) (Nat.le_trans h z)
  exact ⟨buried b d,windowCopy f g a e w d (by omega)⟩

theorem genuine (z l : Nat) (p : Point)
    (v : Visit (install z) Launch.program.d l p) (b : tap (install z) p=true) : 0<l := by
  cases v with
  | first => exact False.elim (running z ((status (start z)).mp b))
  | next => omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
