import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortLaunchWitness

/-!
A preparatory interval of high pulses brings the western program across the stationary launch site. This is the same orbit, at actual positive dates.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

namespace Launch

variable {M : Machine} {G i r D : Nat} {x : Row}

theorem unchanged (h : Room M G) (n : Nat) :
    Catch.shifted M G n=Catch.shifted M G (n%M.d) := by
  have e : Balanced.base G n=Balanced.base G (n%M.d)+Balanced.base G (M.d*(n/M.d)) := by
    rw [Balanced.base,Balanced.base,Balanced.base,←Nat.mul_add,←Nat.mul_add,Nat.mod_add_div]
  funext k
  have a := congrFun (Balanced.repeats h (n/M.d)) (k+Balanced.base G (n%M.d))
  rw [Catch.shifted,Catch.shifted,e,Flow.after,←Nat.add_assoc]
  exact a

theorem pulse (h : Room M G) (f : Live x M G i) (l : wait D≤horizon G) :
    ∃y,Tag.Return.Fresh y (Catch.shifted M G i) (i-wait D/15) ∧
      Flow.Relay.move x (wait D,0)=home y := by
  obtain ⟨b,a,A,r,t,p,u,v,q,rfl⟩ := f
  have m : t+wait D/15+(i-wait D/15)=Tandem.cycle G*r+A := by omega
  have g := Catch.fresh h p (Nat.le_trans u (Nat.le_add_right t (wait D/15))) m
  rw [unchanged h r,q,←unchanged h i] at g
  refine ⟨_,g,?_⟩
  rw [moves,Flow.Relay.joined,Tandem.point,Tandem.point,Nat.mul_add,(duration D).2.2]
  simp [Flow.Paths.join]

theorem literal {j : Nat} (f : Tag.Return.Fresh x (Catch.shifted M G i) j) (k : Nat) :
    x (407-↑k)=Flow.film (Catch.shifted M G i) 0 k := by
  obtain ⟨a,n,B,_,rfl⟩ := f
  rw [Flow.row,Double.config,RingScan.row,if_neg (by omega),Flow.ready,Flow.page,Rec.concat,
    if_neg (by omega)]
  apply congrArg (Flow.film (Catch.shifted M G i) 0)
  omega

theorem actual (h : Room M G) (f : Live x M G i) (l : wait D≤horizon G) :
    headBit x D=Flow.film (Catch.shifted M G i) 0 (8698+D+tag D) := by
  obtain ⟨y,g,w⟩ := pulse h f l
  have a := congrFun w (408-↑(wait D))
  have p := (lookup D).1
  rw [Flow.Relay.move,Flow.view,home,Flow.Relay.move,Flow.view,Rule30.run] at a
  simp only [Int.natCast_zero,Int.add_zero,Int.sub_zero,Int.sub_add_cancel] at a
  rw [headBit,a,show (408:Int)-↑(wait D)-↑(8702:Nat)=407-↑(8698+D+tag D : Nat)
    by unfold wait;omega,literal g]

theorem sample (h : Room M G) (f : Live x M G i) (l : wait D≤horizon G) :
    headBit x D=Flow.film (bank M G) 0
      (Flow.distance (bank M G) (Balanced.base G i)+(8698+D+tag D)) := by
  have e := Flow.tailAt (bank M G) 0 (Balanced.base G i)
  rw [(Balanced.complete h i).1] at e
  rw [actual h f l,Catch.shifted,←e,drop]

end Launch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
