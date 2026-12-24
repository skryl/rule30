import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeEast

/-!
A fresh long pulse preserves an explicit plate. West of its light cone the same word persists for every active register, uniformly over the entire frame.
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

namespace East
open Rule30.TrackFront.Wake (Tile Key mass trim margin)

variable {M : Machine} {x y : Row} {G i j k : Nat}

theorem head (f : Active x M G i) : copy x 407 := by
  intro z l
  rw [film f,Flow.splitFilm,Flow.emit,Rec.concat,
    if_pos (by unfold Flow.size Chain.span;omega),
    Flow.block,Rec.concat,if_pos l]
  rfl

theorem quiet (f : Active x M G i) (g : Active y M G j)
    (t : Nat) (a : Int) (l : a+↑t<408) :
    Rule30.run x t a=Rule30.run y t a := by
  induction t generalizing a with
  | zero => exact common f g _ (by omega)
  | succ t ih =>
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,
      ih (a-1) (by omega),ih a (by omega),ih (a+1) (by omega)]

theorem spanEq (G d : Nat) : length G d=Balanced.period G d := (width G d).symm

def origin (G d k : Nat) : Int := 407+↑(15*k:Nat)-↑(2*length G d:Nat)

theorem signal (h : Room M G) (f : Active x M G i) (l : 15*k≤duration G M.d) :
    copy (Rule30.run x (15*k)) (origin G M.d k) := by
  let y := Balanced.inputRow M G k
  have g : Active y M G k := Balanced.loadedRow ..
  have s := Tandem.restore (r:=0) (p:=k) (v:=0) h g
    (by rw [Nat.mul_zero];omega) (by rw [Nat.mul_zero];omega) ⟨0,by rw [Nat.mul_zero]⟩
  have b := (stride h).2.2
  intro z r
  have u := head s z r
  have a := west h s (407-↑z) (by omega)
  have e := west h s (407-↑z-↑(Balanced.period G M.d)) (by omega)
  rw [←spanEq] at a e
  rw [quiet f g _ _ (by unfold origin;omega),←u,←a,←e]
  dsimp only [Flow.Relay.move,Flow.view,Tandem.point]
  exact congrArg (Rule30.run y (15*k)) (by unfold origin;simp;omega)

theorem anchor (h : Room M G) (f : Active x M G i) (t : Nat) (l : t≤duration G M.d) :
    ∃a : Int,408-↑(2*length G M.d:Nat)-53≤a ∧ a≤405 ∧ Key (Rule30.run x t) a := by
  have r : 15*(t/15)≤duration G M.d := by omega
  obtain ⟨a,v,u,e⟩ := phase (signal h f r) (show t%15<15 by omega)
  rw [←Rule30.run_add,Nat.div_add_mod] at e
  have c := (stride h).2.2
  unfold origin at v u
  exact ⟨a,by omega,by omega,e⟩

end East

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
