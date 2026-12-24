import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeProbe

/-!
A discharged front always differs from the periodic extension of its literal western stock.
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

variable {M : Machine} {G i j : Nat} {x y : Row}

theorem film (f : Active x M G i) (k : Nat) :
    x (407-↑k)=Flow.film (bank M G) 0 k := by
  obtain ⟨a,n,B,_,rfl⟩ := f
  rw [Flow.row,Double.config,RingScan.row,if_neg (by omega),Flow.ready,Flow.page,Rec.concat,
    if_neg (by omega)]
  apply congrArg (Flow.film (bank M G) 0)
  omega

theorem common (f : Active x M G i) (g : Active y M G j) (s : Int) (l : s<408) :
    x s=y s := by
  have e := (film f (407-s).toNat).trans (film g (407-s).toNat).symm
  rwa [show 407-↑(407-s).toNat=s by omega] at e

theorem west (h : Room M G) (f : Active x M G i) (s : Int) (l : s<408) :
    x (s-↑(Balanced.period G M.d))=x s := by
  have e := (film f (Balanced.period G M.d+(407-s).toNat)).trans
    ((Balanced.periodic h _).trans (film f _).symm)
  rwa [show 407-↑(Balanced.period G M.d+(407-s).toNat:Nat)=s-↑(Balanced.period G M.d)
    by omega,show 407-↑(407-s).toNat=s by omega] at e

theorem width (G d : Nat) : Balanced.period G d=181116*G*d := by
  rw [Balanced.period,Nat.mul_left_comm G 4 d,Nat.mul_assoc 181116]
  omega

theorem wide (h : Room M G) : 0<Balanced.period G M.d := by
  rw [width]
  exact Nat.mul_pos (Nat.mul_pos (by decide) (Balanced.positive h)) M.pos

theorem prior (h : Room M G) (f : Active x M G i) :
    x (408-↑(Balanced.period G M.d))=true := by
  let p := Tandem.cost G*M.d
  let z := Balanced.inputRow M G (p+1)
  have e : Active z M G (p+1) := Balanced.loadedRow ..
  have q := Tandem.restore (r:=0) (p:=p) (v:=1) h e
    (by rw [Nat.mul_zero];omega) (by rw [Nat.mul_zero];omega) ⟨0,by rw [Nat.mul_zero]⟩
  have y := Tandem.threshold (r:=M.d) (p:=p) h e (Nat.le_refl p) (by omega)
  rw [bne_iff_ne.mpr (show p≠Tandem.cycle G*M.d+(p+1) by omega)] at y
  rw [common f q _ (by have := wide h;omega),width]
  dsimp only [Flow.Relay.move,Flow.view,Tandem.point,tap] at y ⊢
  exact (congrArg (Rule30.run z (15*p)) (by simp;omega)).trans y

theorem low (h : Room M G) (f : Active x M G 0) : x 408=false := by
  have e := Tandem.threshold (r:=0) (p:=0) h f (by simp) (by simp)
  simpa [Tandem.point,tap,Rule30.run] using e

theorem marked (h : Room M G) (f : Active x M G 0) : Marked x 408 :=
  ⟨_,wide h,west h f,by rw [prior h f,low h f];decide⟩

theorem left (h : Room M G) (f : Active x M G 0) (g : Active y M G 0) :
    ∀s≤408,x s=y s := by
  intro s t
  by_cases b : s=408
  · rw [b,low h f,low h g]
  exact common f g s (by omega)

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
