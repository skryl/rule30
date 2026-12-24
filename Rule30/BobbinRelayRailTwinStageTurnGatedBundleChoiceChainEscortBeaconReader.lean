import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortBeaconMotion

/-!
A repeated unit with one common return stride and no transported lane.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Beacon
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Dwell (Supported ready lane key delay frame hit strike atSlot span beta base charge tape cost frames place distance length origin initialFrame pin)

open Two.Ray (Table)
variable {m d i j k : Nat} {x : Row} {E : Point → Bool} {p q : Point} {u : Table m}

def next (x : Row) (d : Nat) (E : Point → Bool) (p q : Point) :=
  tap x p=true ∧ ∃a,sweep x d E p a ∧
    ∃h,heard x d a h ∧ depart x d a h q

inductive Visit (x : Row) (d : Nat) (E : Point → Bool) : Nat → Point → Prop
  | first {p} : Dwell.initial x d p → Visit x d E 0 p
  | more {k p q} : Visit x d E k p → next x d E p q → Visit x d E (k+1) q

def seen (x : Row) (d : Nat) (E : Point → Bool) :=
  ∃k p,Visit x d E k p ∧ tap x p=false

theorem step (a : Allows (machine u).d E) (f : Dwell.ready x (machine u) i)
    (v : Valid m j) (g : 0<j) (l : i≤j) :
    next x (machine u).d E (Dwell.strike (machine u).d i j) q ↔
      ¬(machine u).done j ∧ q=Dwell.strike (machine u).d i ((machine u).next j) := by
  have b : tap x (Dwell.strike (machine u).d i j)=true ↔ ¬(machine u).done j := by
    rw [←(Dwell.reports f j).2];cases tap _ _ <;> decide
  constructor
  · rintro ⟨z,y,r,h,s,w⟩
    have x₁ := b.mp z
    obtain rfl := (common a f v g l x₁).mp r
    obtain rfl := (recoverKey f v l x₁).mp s
    exact ⟨x₁,(correct (supports u) f l x₁).mp w⟩
  rintro ⟨z,rfl⟩
  exact ⟨b.mpr z,_,(common a f v g l z).mpr rfl,_,(recoverKey f v l z).mpr rfl,
    (correct (supports u) f l z).mpr rfl⟩

theorem history (a : Allows (machine u).d E) (f : Dwell.ready x (machine u) i)
    (v : Valid m i) (g : 0<i) (w : Visit x (machine u).d E k p) :
    let j := iterateSource (machine u).next i k
    Valid m j ∧ i≤j ∧ p=Dwell.strike (machine u).d i j := by
  induction w with
  | first t => exact ⟨v,Nat.le_refl _,(Dwell.first f).mp t⟩
  | more _ y ih =>
    dsimp only
    rw [Spine.extend]
    obtain ⟨z,t,rfl⟩ := ih
    obtain ⟨b,e⟩ := (step a f z (Nat.lt_of_lt_of_le g t) t).mp y
    exact ⟨update z b,Nat.le_trans t (Nat.le_of_lt (Flash.grows (supports u).1 b)),e⟩

end Escort.Beacon

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
