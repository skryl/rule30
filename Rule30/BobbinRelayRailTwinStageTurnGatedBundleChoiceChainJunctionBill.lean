import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainJunctionGeometry

/-!
The bounded field pair supplies the entire correction to a linear slope.
The one meeting leaves exactly d times the next value.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Junction
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded channels weight payment)
open Flow.Paths (Point tap localStep)

variable {M : Machine} {G d A a i w z : Nat}

def invoice (d w : Nat) := if w=0 then 0 else w+(d-1)
def balance (G d z w : Nat) := scale G*d+z-1-invoice d w
def routeSize (d i : Nat) := d+(span d+1)*i

def spent (M : Machine) (G A i : Nat) :=
  balance G M.d (Balanced.weight M i) (payment M i)+(A+speed G M.d (Charged.line M i).a)*i
def endpoint (M : Machine) (G A i : Nat) := beat G (routeSize M.d i) (spent M G A i)

theorem adequate (p : 0<d) (l : d≤G) (y : w<G) (u : 0<z) :
    balance G d z w+invoice d w+1=scale G*d+z := by
  have a := Nat.le_mul_of_pos_right (scale G) p
  unfold balance invoice
  rw [scale] at a ⊢
  split <;> omega

theorem exactFee (M : Machine) (i : Nat) :
    invoice M.d (payment M i)=M.d*(Charged.line M i).b := by
  rw [invoice,payment,Balanced.fee]
  have := M.pos
  cases (Charged.line M i).b with
  | zero => simp
  | succ k => simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,Nat.mul_succ];omega

theorem cost (M : Machine) (i : Nat) :
    M.d*M.next i+Balanced.weight M i=
      (Charged.line M i).a*i+invoice M.d (payment M i)+1 := by
  have k := congrArg ((Charged.line M i).a*·) (Nat.mod_add_div i M.d)
  dsimp only at k
  rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm _ M.d,Nat.mul_assoc] at k
  rw [exactFee,Charged.evaluate,Balanced.weight,Nat.mul_add M.d]
  omega

theorem times (g : 0<G) (p : 0<d) (v : a≤G) (i : Nat) :
    speed G d a*i+a*i=scale G*(span d*i) := by
  have e : 0<span d := by rw [span];omega
  have y := Nat.le_mul_of_pos_right (scale G) e
  rw [←Nat.add_mul,speed,Nat.sub_add_cancel (by rw [scale] at y ⊢;omega),Nat.mul_assoc]

theorem extent (p : 0<d) (i : Nat) :
    i≤routeSize d i ∧ routeSize d i=d*(1+2*i) := by
  unfold routeSize span
  rw [Nat.sub_add_cancel (by omega),Nat.mul_add d 1,Nat.mul_one,←Nat.mul_assoc d 2,Nat.mul_comm d 2]
  have := Nat.le_mul_of_pos_left i (show 0<2*d by omega)
  omega

theorem funding (h : Room M G) (A i : Nat) :
    spent M G A i+M.d*M.next i+scale G*i=A*i+scale G*routeSize M.d i := by
  have e := adequate M.pos h.1 (h.2 i).2.2
    (show 0<Balanced.weight M i by unfold Balanced.weight;omega)
  have y := cost M i
  have b := times (Balanced.positive h) M.pos (Balanced.stride h i) i
  rw [spent,Nat.add_mul A,routeSize,Nat.succ_mul,Nat.mul_add (scale G),Nat.mul_add (scale G)]
  omega

theorem landing (M : Machine) (G A i : Nat) :
    lead G M.d A (Charged.line M i).a
      (balance G M.d (Balanced.weight M i) (payment M i)) i=endpoint M G A i := by
  rw [lead,Balanced.sum];rfl

end Junction

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
