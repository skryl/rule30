import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortCatchClock

/-!
The data probe does not test a separate halt wire. Low at the launch cell guarantees a live branch. All three remaining fields are read from the original taps.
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

namespace Catch
open Flow.Paths (join)

variable {M : Machine} {G i a z w : Nat} {x : Row} {p : Point}

def Fields (x : Row) (G a z w : Nat) :=
  0<a ∧ a<G ∧ 0<z ∧ z≤G ∧ 0<w ∧ w<G ∧
  (tap x (Balanced.wire G (some a))=false ∧ tap x (Junction.reach G z)=true ∧
    tap x (Junction.slot G z w)=false) ∧
  (∀j,0<j → j<a → ¬ tap x (Balanced.wire G (some j))=false) ∧
  (∀j,0<j → j<z → ¬ tap x (Junction.reach G j)=true) ∧
  (∀j,0<j → j<w → ¬ tap x (Junction.slot G z j)=false)

def atLow (G d i : Nat) := Junction.mark G (Junction.pace G d) i

theorem dataTurn (h : Room M G) (v : 2≤G)
    (f : repeatable x M G i) (l : 0<i)
    (r : first (shore x G) G (dataStep G M.d) p) :
    west G p=atLow G M.d i := by
  obtain ⟨j,a,t⟩ := Escort.dataTurn.mp (bypass (reach v M.pos).2 (away h f l) r)
  rw [←t,(Junction.located h f).mp a]
  rfl

theorem dataExists (h : Room M G) (v : 2≤G)
    (f : repeatable x M G i) (l : 0<i) :
    ∃p,first (shore x G) G (dataStep G M.d) p ∧ west G p=atLow G M.d i :=
  beginAt (reach v M.pos).2 (away h f l)
    (Escort.dataTurn.mpr ⟨_,(Junction.located h f).mpr rfl,rfl⟩)

theorem fields (h : Room M G) (g : Growing M) (v : 2≤G)
    (f : repeatable x M G i) (l : ¬M.done i) :
    Fields (Flow.Relay.move x (atLow G M.d i)) G a z w ↔
    a=(Charged.line M i).a ∧ z=Balanced.weight M i ∧ w=payment M i := by
  have u : Spine.scans x G M.d i (Charged.line M i).a (Balanced.weight M i) (payment M i) :=
    (Spine.sampled h g v f).mpr ⟨l,rfl,rfl,rfl,rfl⟩
  have t := (branch.mp u).2.2.2.2.2.2.2.2.1
  have y := Spine.sampled (k:=i) (a:=a) (z:=z) (w:=w) h g v f
  rw [branch,Junction.located h f] at y
  simp only [Tandem.read,t,l,true_and,Bool.true_eq_false,not_false_eq_true] at y
  exact y

end Catch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
