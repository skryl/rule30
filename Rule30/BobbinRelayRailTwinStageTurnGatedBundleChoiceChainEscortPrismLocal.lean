import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortPrismRange

/-!
Both arms stay in their forward light cones on one common clock.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Prism
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Beacon (Valid)
open Two.Ray (Table)
open Dwell (Supported ready lane key delay frame hit strike atSlot span beta base charge tape cost frames place distance length origin initialFrame pin)

variable {d : Nat} {q : Control} {m : Move} {v : Mode} {x y : Bool}

def Bounded (d : Nat) (u : Cursor) :=
  0<u.tick ∧ u.tick≤1000000000*Dwell.base d ∧ u.left≤2*u.tick ∧ u.right≤2*u.tick

theorem offsets (u : Mode) : u.offset.1≤31665 ∧ u.offset.2≤46413 := by
  cases u <;> simp [Mode.offset,GuardRun.gate,Dwell.pin]

theorem sized (b : 882≤d) (s : select d x y v=some m) : Safe d v m := by
  cases v with
  | gate h =>
    rw [select] at s
    split at s
    · split at s
      · cases s;exact (burst b _).1
      cases s;exact (direct b (.gate h) h 0 .back).1
    split at s
    · cases s;exact (burst b _).2.1
    contradiction
  | wait k =>
    rw [select] at s
    split at s
    · cases s;exact (direct b _ 0 0 _).2.1
    split at s
    · cases s;exact (direct b _ 0 0 _).2.1
    cases s;exact (burst b _).2.2
  | back =>
    rw [select] at s
    split at s
    · cases s;exact (direct b _ 0 0 _).2.1
    cases s;exact (direct b _ 0 1 .back).2.2
  | hear k =>
    rw [select] at s
    split at s
    · cases s;exact (direct b _ 0 _ .back).2.2
    cases s;exact jumps b _ _

theorem localMotion (s : Safe d q.mode m) : Bounded d (displacement q m) := by
  have z := offsets q.mode
  have u := offsets m.out
  have t := q.phase.isLt
  dsimp only [Bounded,displacement,advance]
  obtain ⟨a,b,c,w⟩ := s
  rcases w with h|⟨h,e⟩|h
  · omega
  · rw [e];omega
  omega

theorem forward {bits : Bool × Bool} {a : Control × Cursor} (b : 882≤d)
    (s : decision d q bits=some a) : Bounded d a.2 := by
  rw [decision] at s
  cases e : select d bits.1 bits.2 q.mode with
  | none => rw [e] at s;contradiction
  | some m =>
    rw [e] at s
    cases s
    exact localMotion (sized b e)

end Escort.Prism

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
