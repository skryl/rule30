import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortTriggerPath

/-!
The triggered progression and the clock have exactly one co-located return. Only their joint event disambiguates the many coherent candidate registers.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Trigger
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

variable {M : Machine} {x : Row} {i n : Nat} {p : Point}

def landing (M : Machine) (i : Nat) := Launch.guide (width M.d) M.d i (M.next i)

theorem position (h : Supports M) (g : Growing M) (d : 2≤M.d) (f : Live x M i)
    (l : x 408=false) :
    Data x M.d p ∧ Clock x (width M.d) M.d p ↔ p=landing M i := by
  have a : ¬M.done i := fun e => Bool.false_ne_true (l.symm.trans ((stop h f).mpr e))
  rw [route h f l,clockPath h d f]
  have m := Nat.mod_lt i M.pos
  constructor
  · rintro ⟨⟨q,e⟩,⟨j,y⟩⟩
    have w := ((Launch.contact (wide _) m).mp (e.trans y.symm)).2.2
    rw [←y,w,landing,Launch.value a]
  rintro rfl
  have y := Nat.zero_lt_of_lt (Spine.rising g a).1
  refine ⟨⟨i/M.d,(Launch.contact (wide _) m).mpr ⟨rfl,rfl,Launch.value a⟩⟩,⟨M.next i-1,?_⟩⟩
  rw [Nat.sub_add_cancel y]
  rfl

theorem again (h : Supports M) (g : Growing M) (d : 2≤M.d) (f : Live x M i)
    (l : x 408=false) (a : Data x M.d p) (b : Clock x (width M.d) M.d p) :
    0<p.1 ∧ Live (Flow.Relay.move x p) M (M.next i) := by
  have m : ¬M.done i := fun e => Bool.false_ne_true (l.symm.trans ((stop h f).mpr e))
  have y := (Spine.rising g m).1
  obtain rfl := (position h g d f l).mp ⟨a,b⟩
  refine ⟨?_,effect h f (Nat.le_trans f.1 (Nat.le_of_lt y))⟩
  have k := Nat.mul_pos (Nat.mul_pos (show 0<123360 by decide)
    (show 0<width M.d by have := wide M.d;omega)) (show 0<(M.d-1)*i+M.next i by omega)
  rw [landing,Launch.path,Spine.formula]
  dsimp only
  omega

theorem alternate (h : Supports M) (g : Growing M) (d : 2≤M.d) (f : Live x M i)
    (l : x 408=false) (b : Launch.horizon (width M.d)≤n) :
    let p := Launch.guide (width M.d) M.d i n
    Clock x (width M.d) M.d p ∧ Live (Flow.Relay.move x p) M n ∧
      (tap x p=true ↔ M.done n) ∧ (Data x M.d p ↔ n=M.next i) := by
  have u : 0<n := positive (effect h f b)
  have c : Clock x (width M.d) M.d (Launch.guide (width M.d) M.d i n) := by
    refine (clockPath h d f).mpr ⟨n-1,?_⟩
    rw [Nat.sub_add_cancel u]
  refine ⟨c,effect h f b,?_,?_⟩
  · rw [Catch.raw]
    exact stop h (effect h f b)
  constructor
  · intro r
    exact ((Launch.same (wide _) M.pos).mp ((position h g d f l).mp ⟨r,c⟩)).2
  intro e
  subst n
  exact ((position h g d f l).mpr rfl).1

end Escort.Trigger

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
