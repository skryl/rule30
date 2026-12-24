import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeDialAudible

/-!
Exactly q Boolean coordinates suffice to compare any two readings modulo 2^q, without a bound on their time separation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Wake
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

namespace Dial

variable {D : Nat} {b : Nat → Nat → Bool}

def banked (b : Nat → Nat → Bool) (D : Nat) :=
  ∀q t,b q (t+D*2^q)=(!b q t)

def packet (b : Nat → Nat → Bool) (r t : Nat) : Fin r → Bool :=
  fun k => b k.val t

theorem repeated (h : banked b D) (k t n : Nat) :
    b k (t+D*2^k*n)=(if n%2=0 then b k t else !b k t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,h,ih]
    by_cases y : n%2=0
    · rw [if_pos y,if_neg (by omega)]
    rw [if_neg y,if_pos (by omega),Bool.not_not]

theorem topBit (h : banked b D) (k t n : Nat) :
    b k (t+D*(2^k*n))=b k t ↔ n%2=0 := by
  rw [←Nat.mul_assoc,repeated h]
  split
  · exact iff_of_true rfl (by assumption)
  rename_i e
  exact iff_of_false (by cases b k t <;> decide) e

theorem addDigit (b : Nat → Nat → Bool) (t u r : Nat) :
    packet b (r+1) t=packet b (r+1) u ↔
      packet b r t=packet b r u ∧ b r t=b r u := by
  constructor
  · intro e
    exact ⟨funext fun i => congrFun e ⟨i,by omega⟩,congrFun e ⟨r,by omega⟩⟩
  rintro ⟨p,q⟩
  funext i
  by_cases y : i.val=r
  · rw [packet,packet,y]
    exact q
  exact congrFun p ⟨i,by omega⟩

theorem measures (h : banked b D) (r t n : Nat) :
    packet b r (t+D*n)=packet b r t ↔ 2^r ∣ n := by
  induction r with
  | zero =>
    constructor
    · intro _
      exact ⟨n,by simp⟩
    intro _
    funext k
    exact Fin.elim0 k
  | succ r ih =>
    rw [addDigit,ih,Nat.pow_succ]
    constructor
    · rintro ⟨⟨m,rfl⟩,e⟩
      have u := (topBit h r t m).mp e
      refine ⟨m/2,?_⟩
      rw [Nat.mul_assoc,show 2*(m/2)=m by omega]
    rintro ⟨m,rfl⟩
    rw [Nat.mul_assoc]
    exact ⟨⟨_,rfl⟩,(topBit h r t (2*m)).mpr (by omega)⟩

end Dial

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
