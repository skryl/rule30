import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowEdgeResult

/-! Each synthetic row has a half-line of ones and at most one extra one. The entire pattern translates periodically at a fixed subluminal speed. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Relay
open Paths Two.Residue

namespace Edge

def cut (d i t : Nat) : Int := (base d i t+1)*W d
def on (d i t : Nat) : Prop := clock d i t<base d i t*T d+bump d

theorem isolated (d : Nat) (w q : Int) :
    w/W d=q ∧ w%W d=1120 ↔ w=q*W d+1120 := by
  constructor
  · rintro ⟨v,u⟩
    have e := Int.ediv_add_emod w (W d)
    rw [v,u,Int.mul_comm] at e
    exact e.symm
  rintro rfl
  have p := Int.ne_of_gt (widthPos d)
  have z := highPhase d 0
  simp only [Int.ofNat_zero,Int.mul_zero,Int.zero_add] at z
  rw [Int.add_comm,Int.add_mul_ediv_right _ _ p,Int.mul_comm q,Int.add_mul_emod_self_left,
    z.1,z.2]
  exact ⟨by omega,rfl⟩

theorem shape (d i t : Nat) (x : Int) :
    field d i t x=true ↔ x≤↑t+408-cut d i t ∨
      x=↑t+408-cut d i t+(W d-1120) ∧ on d i t := by
  let w := (↑t : Int)+408-x
  have z := Int.ediv_lt_iff_lt_mul (a:=w) (b:=base d i t+1) (widthPos d)
  have k : base d i t<w/W d ↔ x≤↑t+408-cut d i t := by unfold cut w at *;omega
  rw [field,scan,k,←and_assoc,isolated]
  unfold cut on
  rw [Int.add_mul,Int.one_mul]
  omega

def ticks (d : Nat) := cost d*(d+1)+15
def west (d : Nat) := W d*P d-T d

theorem dateEq (d : Nat) : (↑(ticks d) : Int)=T d := by
  simp [ticks,T,K,P]

theorem rate (d : Nat) : 0<west d ∧ west d<↑(ticks d) := by
  have a : 1≤P d := by unfold P;omega
  have e : K d+16≤W d := by unfold W K cost Paths.width;omega
  have b : W d≤2*K d := by unfold W K cost Paths.width;omega
  have l := Int.mul_le_mul_of_nonneg_right e (show 0≤P d by omega)
  have u := Int.mul_le_mul_of_nonneg_right b (show 0≤P d by omega)
  rw [Int.add_mul] at l
  rw [Int.mul_assoc] at u
  rw [dateEq]
  unfold west T
  omega

theorem travelling (d i t : Nat) (x : Int) :
    field d i (t+ticks d) (x-west d)=field d i t x := by
  rw [field,field,Int.ofNat_add,dateEq,west]
  rw [show ↑t+T d+408-(x-(W d*P d-T d))=↑t+408-x+W d*P d by omega]
  exact shift ..

end Edge

end Relay

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
