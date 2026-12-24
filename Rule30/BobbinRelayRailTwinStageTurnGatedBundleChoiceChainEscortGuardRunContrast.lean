import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortGuardRunFixed

/-!
The split is sensitive to the loaded front. With one extra unit of quotient, the complete western bank, every trigger pulse and each earlier pair still agree, but the same two locations now give 11.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.GuardRun
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

variable {M : Machine} {i j : Nat} {x : Row}

/-- A separate initial row with one extra unit of quotient. It is
never inserted into the original trajectory. -/
def extra (M : Machine) (i : Nat) :=
  let n := units M.d*(i+M.d)
  Trigger.home (Flow.row (Flow.input n) (Flow.extent n) (Flow.bias n) 0
    (Trigger.bank (Trigger.width M.d) (cards M (i+M.d))))

theorem loaded (f : Live x M i) : Live (extra M i) M (i+M.d) :=
  ⟨Nat.le_trans f.1 (Nat.le_add_right _ _),_,⟨_,_,_,Flow.load _,rfl⟩,rfl⟩

theorem literal (f : Live x M i) (k : Nat) :
    x (24021-↑k)=Flow.film (Trigger.bank (Trigger.width M.d) (cards M i)) 0 k := by
  obtain ⟨_,y,a,rfl⟩ := f
  rw [Trigger.home,Flow.Relay.move,Flow.view,Rule30.run,Int.natCast_zero,Int.add_zero,
    show (24021:Int)-↑k-↑(23614:Nat)=407-↑k by omega]
  exact Trigger.literal a k

theorem samePath (M : Machine) (i j : Nat) : path M (i+M.d) j=path M i j := by
  have t := (Balanced.phase M i 1).1
  rw [Nat.mul_one] at t
  rw [path,path,t,Nat.add_mod_right]

theorem contrast (h : Trigger.Supports M) (g : Fast M) (f : Live x M i)
    (l : ¬M.done i) :
    let y := extra M i
    (∀k : Nat,x (24021-↑k)=y (24021-↑k)) ∧
    (∀t,15*t+2≤Trigger.width M.d →
      Rule30.run x (326940*t) 408=Rule30.run y (326940*t) 408) ∧
    (∀j<i/M.d,guard x (path M i j)=guard y (path M i j)) ∧
    guard x (strike M i)≠(true,true) ∧ guard y (strike M i)=(true,true) := by
  have z := loaded f
  have eq : i%M.d=(i+M.d)%M.d := (Nat.add_mod_right ..).symm
  have a : ¬M.done (i+M.d) := by rw [←Trigger.zero,←Trigger.sameCard eq,Trigger.zero];exact l
  have w : ∀j≤i/M.d,guard (extra M i) (path M i j)=(true,true) := by
    intro j v
    rw [←samePath]
    apply before h g z a
    rw [Nat.add_div_right _ M.pos]
    omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro k
    rw [literal f,literal z,cycle eq]
  · intro t p
    rw [delayed h f p,delayed h z p,Trigger.sameCard eq]
  · intro j t
    rw [before h g f l t,w j (Nat.le_of_lt t)]
  · rw [hit h g f l]
    cases Trigger.card M (M.next i)==0 <;> decide
  rw [←atEnd l]
  exact w _ (Nat.le_refl _)

end Escort.GuardRun

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
