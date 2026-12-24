import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwell

/-!
Assign a separate lane and a delay slot to every command in a single periodic table.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Dwell
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

variable {M : Machine} {d h m j k : Nat}

def cell (d : Nat) := 24000*d
def span (d : Nat) := 42*cell d
def base (d : Nat) := cell d*(d+1)
def stride (d : Nat) := base d+20
def beta (d : Nat) := 42*base d
def charge (d : Nat) := span d*d

def offset (d m h : Nat) := stride d*m+h
def rank (d r : Nat) := r%cell d/20
def wire (d r : Nat) := r%cell d%20
def index (d r : Nat) :=
  let v := offset d (rank d r) (wire d r)
  (r+charge d*v-v)/span d

theorem measures (a : 0<d) : 24000≤cell d ∧ 24000≤base d ∧
    0<span d ∧ 0<charge d ∧ beta d=span d+charge d := by
  have p : 0<span d := by unfold span cell;omega
  have r := Nat.mul_pos p a
  have b : 24000≤cell d := by unfold cell;omega
  have y := Nat.le_mul_of_pos_right (cell d) (show 0<d+1 by omega)
  refine ⟨b,Nat.le_trans b y,p,r,?_⟩
  rw [beta,base,charge,span,←Nat.mul_assoc,Nat.mul_succ];omega

theorem phase (a : 0<d) (b : m<1152*d) (l : h<20) (j : Nat) :
    let r := span d*j+offset d m h
    rank d r=m ∧ wire d r=h ∧ index d r%d=j%d := by
  let r := span d*j+offset d m h
  have p := (measures a).2.2.1
  have u := (measures a).1
  have e : r%cell d=20*m+h := by
    have t : r=20*m+h+cell d*(42*j+(d+1)*m) := by
      unfold r offset stride span base
      rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_add (cell d) (42*j),Nat.mul_left_comm (cell d) 42,
        Nat.mul_assoc (cell d)]
      omega
    rw [t,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by unfold cell;omega)]
  have x : rank d r=m := by
    rw [rank,e,Nat.add_comm,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt l,Nat.zero_add]
  have y : wire d r=h := by
    rw [wire,e,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]
  refine ⟨x,y,?_⟩
  change index d r%d=j%d
  rw [index,x,y]
  have g (v : Nat) : (span d*j+v+charge d*v-v)/span d%d=j%d := by
    rw [Nat.add_right_comm,Nat.add_sub_cancel,charge,Nat.mul_assoc,
      ←Nat.mul_add,Nat.mul_div_cancel_left _ p,Nat.add_mul_mod_self_left]
  exact g _

end Escort.Dwell

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
