import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedBill

/-!
Consecutive observations on one ray after the local guard update.
The terminals distinguish zero and positive constant terms.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Balanced
open Two.Residue (Machine)

open Charged.Dual.Collision (slotAt guardRay near far pairAt codeAt)
open Tag.Return.Needle (entry slab stamp)
open Flow.Paths (tap Point)

variable {M : Machine} {G i k : Nat} {x : Row}

def delay : Point := (15630,22916)
def payAt (G d a i k : Nat) :=
  Flow.Paths.join (entry G (4*(pitch d*i)+2) (date G d a i k)) delay

theorem position (h : Room M G) (i a t : Nat) :
    payAt G M.d a i t=slotAt (bank M G) (place G M.d i) (date G M.d a i t) := by
  let k := pitch M.d*i
  have y := (paidOut (h.2 k).2.2 (paid h (complete h k)) (paySlot h k)).2.2
  dsimp only [payAt,delay,slotAt,place,entry,slab,stamp,Flow.Paths.join]
  rw [(Tag.Return.motion ..).1,(Tag.Return.motion ..).2,y]
  dsimp only [k,arm,base] at *
  rw [Nat.mul_add G _ 2,Nat.add_mul G G]
  apply Prod.ext <;> dsimp <;> omega

theorem fired (h : Room M G) (f : Active x M G i) (l : k≤Charged.Dual.count M i) :
    let p := payAt G M.d (Charged.line M i).a i k
    let z := k==Charged.Dual.count M i
    let a := Charged.Dual.sign M i
    tap x (guardRay p)=false ∧ tap x (near p)=(!(a && z)) ∧ tap x (far p)=(!(!a && z)) := by
  obtain ⟨u,m,B,v,rfl⟩ := f
  have b := Nat.mul_le_mul_left M.d l
  obtain ⟨a,s⟩ := priced h i
  have r := pairAt (k:=date G M.d (Charged.line M i).a i k)
    v (bank M G) (place G M.d i) (by rw [s];unfold date;omega)
  have e : (date G M.d (Charged.line M i).a i k==
      date G M.d (Charged.line M i).a i (Charged.Dual.count M i))=(k==Charged.Dual.count M i) := by
    apply Bool.eq_iff_iff.mpr
    simp only [date,beq_iff_eq,Nat.add_left_cancel_iff]
    exact ⟨Nat.eq_of_mul_eq_mul_left M.pos,fun g => by rw [g]⟩
  dsimp only at r ⊢
  rw [s,e,a] at r
  rw [position h]
  exact r

theorem read (h : Room M G) (f : Active x M G i) (l : k≤Charged.Dual.count M i) :
    codeAt x (payAt G M.d (Charged.line M i).a i k)=
      if k=Charged.Dual.count M i then Charged.Dual.Collision.terminal (Charged.Dual.sign M i) else Charged.Dual.Collision.more := by
  obtain ⟨a,b,c⟩ := fired h f l
  rw [codeAt,Charged.Dual.Collision.trigger,a,b,c]
  by_cases e : k=Charged.Dual.count M i
  · rw [if_pos e,beq_iff_eq.mpr e]
    cases Charged.Dual.sign M i <;> rfl
  rw [if_neg e,beq_eq_false_iff_ne.mpr e]
  cases Charged.Dual.sign M i <;> rfl

def trainAt (x : Row) (G d a k n : Nat) (s : Bool) :=
  (∀v<n,codeAt x (payAt G d a k v)=Charged.Dual.Collision.more) ∧
    codeAt x (payAt G d a k n)=Charged.Dual.Collision.terminal s

theorem readout (h : Room M G) (f : Active x M G i) {s : Bool} :
    trainAt x G M.d (Charged.line M i).a i k s ↔ k=Charged.Dual.count M i ∧ s=Charged.Dual.sign M i := by
  constructor
  · rintro ⟨a,b⟩
    have c : k=Charged.Dual.count M i := by
      rcases Nat.lt_trichotomy k (Charged.Dual.count M i) with l|l|l
      · rw [read h f (Nat.le_of_lt l),if_neg (by omega)] at b
        exact False.elim (Bool.false_ne_true (congrArg Prod.snd b))
      · exact l
      have t := a _ l
      rw [read h f (Nat.le_refl _),if_pos rfl] at t
      exact False.elim (Bool.false_ne_true (congrArg Prod.snd t).symm)
    subst k
    rw [read h f (Nat.le_refl _),if_pos rfl] at b
    exact ⟨rfl,(congrArg Prod.fst b).symm⟩
  rintro ⟨rfl,rfl⟩
  constructor
  · intro v l
    rw [read h f (by omega),if_neg (by omega)]
  rw [read h f (Nat.le_refl _),if_pos rfl]

end Balanced

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
