import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlasStripe

/-! Choose an explicit number of complete periods so the common western row covers a desired eastern margin and the full cone of one subsequent stride. -/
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

variable {d r m : Nat}

def duration (G d : Nat) := 15*cost G d 1
def extra (G d r : Nat) := r/width G d 1+2
def settle (G d r : Nat) := (8224*G+(scale G-1)+1)*extra G d r

theorem rate (g : 0<G) (u : 0<d) :
    0<duration G d ∧ duration G d≤width G d 1 := by
  have h : 0<8224*G+(scale G-1) := by omega
  unfold duration cost width
  rw [Nat.mul_one,←Nat.mul_assoc 15]
  refine ⟨Nat.mul_pos (Nat.mul_pos (by decide) h) u,Nat.mul_le_mul_right d ?_⟩
  unfold scale
  omega

theorem roomAt (g : 0<G) (u : 0<d) (r : Nat) :
    r+duration G d<width G d (extra G d r) := by
  obtain ⟨b,v⟩ := rate g u
  let w := width G d 1
  have l : r%w<w := Nat.mod_lt r (Nat.lt_of_lt_of_le b v)
  have s : r%w+w*(r/w)=r := Nat.mod_add_div r w
  have eq : width G d (extra G d r)=w*(r/w+2) := by
    dsimp only [extra,w,width]
    simp only [Nat.mul_one, Nat.mul_assoc]
  rw [eq,Nat.mul_add]
  unfold w at *
  omega

theorem before (l : settle G d r≤k) :
    ∃j,k=j+extra G d r ∧ cost G d (extra G d r)≤d*(i+j) := by
  let a := 8224*G+(scale G-1)
  let n := extra G d r
  have h : a*n+n≤k := by
    change (a+1)*n≤k at l
    rw [Nat.succ_mul] at l
    exact l
  refine ⟨k-n,(Nat.sub_add_cancel (by omega : n≤k)).symm,?_⟩
  change a*(d*n)≤d*(i+(k-n))
  rw [Nat.mul_left_comm]
  apply Nat.mul_le_mul_left
  omega

def face (x : Row) (G d k : Nat) := Flow.Relay.move x (point G d k)

theorem sameStock (h : Room M G) (l : settle G M.d r≤k) (i z : Nat) :
    face (rowAt M G i) G M.d k (407+↑(width G M.d (extra G M.d r))-↑z)=
      Flow.film (bank M G) 0 z := by
  obtain ⟨j,rfl,b⟩ := before (i:=i) l
  exact stock h b z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Spine.Atlas
