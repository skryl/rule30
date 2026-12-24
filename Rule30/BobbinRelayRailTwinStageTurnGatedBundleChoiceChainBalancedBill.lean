import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedFront

/-!
The signed account after adjustment. The scan starts from a fixed
offset for every residue, including a passive stop instruction.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Balanced
open Two.Residue (Machine)

variable {M : Machine} {G d a i k : Nat}

def pitch (d : Nat) := d+1
def slope (G d a : Nat) := scale G*pitch d+1-a
def offset (G d : Nat) := 3*G+1-d
def date (G d a i k : Nat) := slope G d a*i + offset G d + d*k
def place (G d i : Nat) := arm G (pitch d*i) 2+(G+1)

theorem bill (d b x : Nat) :
    (fee d b != 0)=(b != 0) ∧
    credit (x+(fee d b+1)) (fee d b)=x+2+d*(b-1) ∧
    b-1+1=b+Charged.Dual.mark b := by
  cases b <;> simp [credit,fee,Charged.Dual.mark] <;> omega

theorem straight (g : 0<G) (u : a≤G) (d i : Nat) :
    slope G d a*i+a*i=scale G*(pitch d*i)+i := by
  have b : scale G≤scale G*pitch d := Nat.le_mul_of_pos_right _ (by unfold pitch;omega)
  rw [←Nat.add_mul,slope,Nat.sub_add_cancel (by unfold scale at *;omega),
    Nat.succ_mul,Nat.mul_assoc]

theorem charge (h : Room M G) (i : Nat) :
    let w := payment M (pitch M.d*i)
    let v := leading M G (pitch M.d*i)
    (w != 0)=Charged.Dual.sign M i ∧ credit (i+(v+(w+1))) w =
      date G M.d (Charged.line M i).a i (Charged.Dual.count M i) := by
  dsimp only [leading,pitch]
  rw [(price M i).1,(price M i).2, payment,←Nat.add_assoc i]
  have b := bill M.d (Charged.line M i).b
    (i+(scale G*(pitch M.d*i)+G+(2*G-weight M i)))
  refine ⟨b.1,?_⟩
  have l := straight (positive h) (stride h i) M.d i
  have m := congrArg ((Charged.line M i).a*·) (Nat.mod_add_div i M.d)
  dsimp only at m
  rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm _ M.d,Nat.mul_assoc] at m
  have y := congrArg (M.d*·) b.2.2
  dsimp only at y
  rw [Nat.mul_succ,Nat.mul_add] at y
  have t := (h.2 i).2.1
  have u := h.1
  unfold weight at t
  unfold pitch at b
  rw [b.2.1,date,offset,Charged.Dual.count,Charged.evaluate,Nat.mul_add M.d _ (Charged.Dual.mark _),Nat.mul_add M.d]
  unfold weight pitch at *
  omega

theorem priced (h : Room M G) (i : Nat) :
    let r := place G M.d i
    let u := bank M G
    (Flow.state u 0 r != 0)=Charged.Dual.sign M i ∧
    credit (i+Flow.earned u 0 r) (Flow.state u 0 r)=
      date G M.d (Charged.line M i).a i (Charged.Dual.count M i) := by
  let k := pitch M.d*i
  have v := paidOut (h.2 k).2.2 (paid h (complete h k)) (paySlot h k)
  dsimp only [place]
  rw [v.1,v.2.1]
  exact charge h i

end Balanced

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
