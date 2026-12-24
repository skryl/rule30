import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellDelay

/-!
A first-high scan selects a location and one of the five lanes. Its state does not store the delay.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Dwell
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

variable {M : Machine} {x : Row} {p q : Point} {i j h : Nat}

inductive Listen (x : Row) (d : Nat) : Point → Point → Nat → Prop
  | find {p h} : pulse x p h → Listen x d p p h
  | more {p q h} : (∀ y,¬pulse x p y) → Listen x d (Flow.Paths.join p (pace d)) q h →
      Listen x d p q h

def listen (x : Row) (d : Nat) (p q : Point) (h : Nat) :=
  Listen x d (Flow.Paths.join p (hop d)) q h

theorem find (s : Supported M) (f : ready x M i) (l : ¬M.done j) :
    listen x M.d (strike M.d i j) q h ↔ q=atSlot M.d i j (delay M j) ∧ h=key M j := by
  obtain ⟨w,a,_⟩ := waitBounds s l
  have k := (s.2.2 j l).1
  have z (t m : Nat) (v : 0<m) (e : m+t=delay M j) :
      Listen x M.d (atSlot M.d i j m) q h ↔ q=atSlot M.d i j (delay M j) ∧ h=key M j := by
    induction t generalizing m with
    | zero =>
      rw [Nat.add_zero] at e
      subst m
      have b := (tested f j w a k).mpr ⟨l,rfl,rfl⟩
      constructor
      · intro u
        cases u with
        | find y => exact ⟨rfl,((tested f j w a y.1).mp y.2).2.2⟩
        | more g _ => exact False.elim (g _ ⟨k,b⟩)
      rintro ⟨rfl,rfl⟩
      exact .find ⟨k,b⟩
    | succ t ih =>
      have u (y : Nat) : ¬pulse x (atSlot M.d i j m) y := by
        rintro ⟨v₁,v₂⟩
        have := ((tested f j v (by omega) v₁).mp v₂).2.1
        omega
      have y := ih (m+1) (by omega) (by omega)
      rw [advance] at y
      constructor
      · intro b
        cases b with
        | find k => exact False.elim (u _ k)
        | more _ g => exact y.mp g
      exact fun e => .more u (y.mpr e)
  rw [listen,beginAt]
  exact z (delay M j-1) 1 (by decide) (by omega)

end Escort.Dwell

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
