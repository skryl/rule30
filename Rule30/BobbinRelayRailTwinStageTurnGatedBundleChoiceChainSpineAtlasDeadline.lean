import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlasSensor

/-! A uniform finite horizon for any signal tested by a finite-state reader on these blocks. Any sufficiently late positive report has a successor at distance at most the number of states. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Spine.Atlas
open RingScan Carry Shadow.Control Counter Growth
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {M : Machine} {x : Row} {G i j k : Nat} {p q : Point}

variable {r n : Nat}

theorem deadline (h : Room M G) (i r : Nat) (s : Sensor n (Packet G M.d)) :
    (∃k,s.hit (packet (rowAt M G i) G M.d r) k) ↔
      ∃k<settle G M.d r+n,s.hit (packet (rowAt M G i) G M.d r) k :=
  s.deadline _ (fun _ a _ b => fixedBlock h a b i i)

theorem following (h : Room M G) (i : Nat) (s : Sensor n (Packet G M.d))
    (u : settle G M.d r+n≤k) (t : s.hit (packet (rowAt M G i) G M.d r) k) :
    ∃j,k<j ∧ j≤k+n ∧ s.hit (packet (rowAt M G i) G M.d r) j := by
  let src := packet (rowAt M G i) G M.d r
  let d := settle G M.d r
  have sameInput : ∀a≥d,∀b≥d,src a=src b := fun _ a _ b => fixedBlock h a b i i
  obtain ⟨a,b,v,z,w,y⟩ := s.repeatState src d
  have m : a+(k-a)=k := Nat.add_sub_of_le (by unfold d at *;omega)
  have q := s.copy src sameInput v (by omega) y (k-a)
  rw [m] at q
  have g := sameInput k (by unfold d;omega) (b+(k-a)) (by omega)
  refine ⟨b+(k-a),by omega,by omega,?_⟩
  change s.hit src k at t
  rw [Sensor.hit,q,g] at t
  exact t

theorem interpreterDeadline (z r : Nat) (s : Sensor n (Packet fixedWidth program.d)) :
    (∃k,s.hit (packet (installed z) fixedWidth program.d r) k) ↔
      ∃k<settle fixedWidth program.d r+n,s.hit (packet (installed z) fixedWidth program.d r) k :=
  deadline (room Rule30.DoubleRelay.Bobbin.Universal.program) (entry z) r s

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Spine.Atlas
