import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedCells

/-!
One bank of probes works for every same-format machine. The bounded opcode
sets the sampling slope. On the selected charge record, the first low marks
the entire unbounded successor. No path needs the additive constant.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Charged
open Two.Residue

open Tag.Return.Needle

variable {M : Machine} {G i k j n a d r : Nat} {x : Row}

/-- Every valid observed opcode and even the passive stop continuation
fit in the same finite interval. -/
theorem bounded (h : Fits M G) (i : Nat) :
    M.d ≤ G ∧ opcode M i + 1 ≤ G ∧ (line M i).a ≤ G := by
  have e : M.d ≤ G := by
    have u := (h 0 M.pos).2
    rw [payment,Nat.zero_mod,Nat.mul_succ] at u
    omega
  have t : opcode M i < G := by
    rw [←(paired M i).1]; exact room h _ (Nat.mod_lt _ (width M))
  refine ⟨e, by omega, ?_⟩
  unfold line
  cases l : M.lookup i with
  | none => exact e
  | some v =>
    rw [opcode,l] at t
    change v.a+1<G at t
    exact Nat.le_of_lt (Nat.lt_of_succ_lt t)

def offset (G d a r : Nat) := G + (d-r) + a*r
def slope (G d a : Nat) := G*step d + factor G - a
def output (G d a r k n : Nat) :=
  entry G (step d*k+1) (slope G d a*k + offset G d a r + d*n)

theorem ample (g : 0<G) (e : a≤G) (u : r<d) :
    G ≤ offset G d a r ∧ offset G d a r ≤ G*(2*d+2) := by
  have w := Nat.mul_le_mul e (Nat.le_of_lt u)
  have l : d≤G*d := Nat.le_mul_of_pos_left d g
  rw [offset,Nat.mul_add,←Nat.mul_assoc G 2 d,Nat.mul_comm G 2,Nat.mul_assoc 2 G d]
  omega

theorem straight (G d : Nat) (e : a≤G) (i : Nat) :
    slope G d a*i + a*i = G*(step d*i) + factor G*i := by
  rw [←Nat.add_mul,slope,Nat.sub_add_cancel (by unfold factor;omega),Nat.add_mul,Nat.mul_assoc]

theorem debit (h : Fits M G) (i : Nat) :
    factor G*i+(G*(step M.d*i+1)+(record M ((step M.d*i+1)%(2*M.d))+1))=
      slope G M.d (line M i).a*i+offset G M.d (line M i).a (i%M.d)+M.d*M.next i := by
  have e : step M.d*i+1=(2*i+1)+2*M.d*i := by rw [step,Nat.add_mul];omega
  have t := amount M i
  rw [Nat.mul_succ,Nat.mul_add] at t
  have v := straight G M.d (bounded h i).2.2 i
  have u := Nat.mod_add_div i M.d
  have l := Nat.mod_lt i M.pos
  have a := congrArg ((line M i).a*·) u
  dsimp only at a
  rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm _ M.d,Nat.mul_assoc] at a
  rw [show (step M.d*i+1)%(2*M.d)=(2*i+1)%(2*M.d) by rw [e,Nat.add_mul_mod_self_left],
    (paired M i).2,Nat.mul_succ,offset,evaluate,Nat.mul_add M.d]
  omega

/-- The first zero after the bounded opcode has adjusted the trajectory
is at the *whole new integer*, including both multiplication and addition. -/
theorem value (h : Fits M G) (f : Live x M G i) (l : n≤M.next i) :
    Flow.Paths.tap x (output G M.d (line M i).a (i%M.d) i n)=(n != M.next i) := by
  have a := Nat.mul_le_mul_left M.d l
  rw [output,centerCell h f _ _ (by rw [debit h];omega),debit h]
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne]
  by_cases e : n=M.next i
  · rw [e];simp
  have t := Nat.mul_lt_mul_of_pos_left (show n<M.next i by omega) M.pos
  omega

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
