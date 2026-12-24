import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedFixed

/-!
Physical equality and threshold outputs from one guard. The rear
and the front credit enter the same plate. Two neighboring sites
report equality and comparison at a fixed delay, for any opcode.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Balanced
open Two.Residue (Machine)

open Flow.Paths (Point tap)
open Charged.Dual.Collision (slotAt near far pairAt)

variable {M : Machine} {G i a : Nat} {x : Row}

def sampleStage (G i a : Nat) := base G i+(G+1+a)
def sampleDate (G i a : Nat) := pace G*i+a+2
def guardAt (G i a : Nat) :=
  Flow.Paths.join (gate G i) (15990*G+14865*a+15660,23483*G+21796*a+22916)

theorem draining (h : Room M G) (i : Nat) (l : a<G) :
    let r := sampleStage G i a
    let w := Charged.opcode M i
    let u := bank M G
    Flow.state u 0 r=w-a ∧
    Flow.earned u 0 r=scale G*i+(max w a+1) ∧
    Tag.Return.fuel u r=G*(4*i)+G := by
  have t := (h.2 i).1
  have e := partialDirect (complete h i) (opSlot h i) (G+1+a) (by omega)
  dsimp only [sampleStage]
  rw [e.1,e.2.1,e.2.2]
  simp only [Tag.Return.left,Tag.Return.paid,Tag.Return.cost,
    if_neg (show ¬G+1+a≤Charged.opcode M i by omega)]
  by_cases v : a<Charged.opcode M i
  · rw [Nat.max_eq_left (by omega),if_pos (by omega)]
    exact ⟨by omega,by omega,trivial⟩
  rw [Nat.max_eq_right (by omega),if_neg (by omega)]
  exact ⟨by omega,by omega,trivial⟩

theorem guardPosition (h : Room M G) (i : Nat) (l : a<G) :
    guardAt G i a=slotAt (bank M G) (sampleStage G i a) (sampleDate G i a) := by
  have y := (draining h i l).2.2
  dsimp only [guardAt,gate,beat,Tag.Return.Needle.stamp,Flow.Paths.join,slotAt,sampleDate]
  rw [(Tag.Return.motion ..).1,(Tag.Return.motion ..).2,y]
  dsimp only [sampleStage,base]
  rw [Nat.add_mul G G]
  apply Prod.ext <;> dsimp <;> omega

theorem discriminator (G i w a : Nat) :
    let z := sampleDate G i a
    let v := credit (i+(scale G*i+(max w a+1))) (w-a)
    let s := w-a != 0
    z≤v ∧ (!(s && (z==v)))=(w != a+1) ∧ (!(!s && (z==v)))=decide (a<w) := by
  dsimp only [sampleDate,pace,credit]
  rw [Nat.succ_mul]
  by_cases e : w≤a
  · rw [Nat.max_eq_right e,Nat.sub_eq_zero_of_le e]
    simp only [bne_self_eq_false,beq_self_eq_true,Bool.toNat_true,
      Bool.false_and,Bool.not_false,Bool.true_and]
    rw [beq_iff_eq.mpr (by omega),bne_iff_ne.mpr (show w≠a+1 by omega),
      decide_eq_false (show ¬a<w by omega)]
    exact ⟨by omega,rfl,rfl⟩
  have b : w-a≠0 := by omega
  rw [Nat.max_eq_left (by omega),bne_iff_ne.mpr b,beq_eq_false_iff_ne.mpr b,
    decide_eq_true (show a<w by omega)]
  simp only [Bool.toNat_false,Bool.true_and,Bool.not_true,Bool.false_and,Bool.not_false]
  by_cases r : w=a+1
  · rw [beq_iff_eq.mpr (by omega),bne_eq_false_iff_eq.mpr r]
    exact ⟨by omega,rfl,trivial⟩
  rw [beq_eq_false_iff_ne.mpr (by omega),bne_iff_ne.mpr r]
  exact ⟨by omega,rfl,trivial⟩

theorem outputs (h : Room M G) (f : Active x M G i) (l : a<G) :
    tap x (near (guardAt G i a))=(Charged.opcode M i != a+1) ∧
    tap x (far (guardAt G i a))=decide (a<Charged.opcode M i) := by
  obtain ⟨u,m,B,v,rfl⟩ := f
  have w := draining h i l
  have d := discriminator G i (Charged.opcode M i) a
  have r := (pairAt (k:=sampleDate G i a) v (bank M G) (sampleStage G i a)
    (by rw [w.1,w.2.1];exact d.1)).2
  rw [w.1,w.2.1,d.2.1,d.2.2] at r
  rw [guardPosition h i l]
  exact r

end Balanced

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
