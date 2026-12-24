import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTandemFront

/-!
Reuse the three bounded serial field scans without any line check.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tandem
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

variable {M : Machine} {G i k a z w : Nat} {x : Row}

/-- Relative to the low in the data scan, first check the stop wire.
The three bounded serial searches use the same taps as Spine. -/
def read (x : Row) (G a z w : Nat) :=
  0<a ∧ a<G ∧ 0<z ∧ z≤G ∧ 0<w ∧ w<G ∧
  (tap x (Balanced.wire G (some a))=false ∧ tap x (Junction.reach G z)=true ∧
    tap x (Junction.slot G z w)=false) ∧
  (¬ tap x (Balanced.wire G none)=false) ∧
  (∀j,0<j → j<a → ¬ tap x (Balanced.wire G (some j))=false) ∧
  (∀j,0<j → j<z → ¬ tap x (Junction.reach G j)=true) ∧
  (∀j,0<j → j<w → ¬ tap x (Junction.slot G z j)=false)

def stop (x : Row) (G d : Nat) :=
  ∃k,opening x G d k ∧ tap (Flow.Relay.move x (out G d k)) (Balanced.wire G none)=false

theorem branch (h : Room M G) (g : Growing M) (v : 2≤G) (f : repeatable x M G i) :
    read (Flow.Relay.move x (out G M.d i)) G a z w ↔
    ¬M.done i ∧ a=(Charged.line M i).a ∧ z=Balanced.weight M i ∧ w=payment M i := by
  have q := revised h f i
  have t := Spine.sampled (k:=i) (a:=a) (z:=z) (w:=w) h g v q
  simp only [Spine.scans,Junction.fields,Junction.armed,Junction.rate,
    Junction.located h q,Junction.command,Junction.select,Junction.fee,
    Bool.false_eq_true,if_false,false_or,true_and] at t
  simp only [read,atWire]
  exact t

theorem finished (h : Room M G) (f : repeatable x M G i) :
    stop x G M.d ↔ M.done i := by
  simp only [stop,located h f,exists_eq_left,atWire]
  have a := Junction.instruction h (Junction.resumes (revised h f i))
    (show bounded G none from Balanced.positive h)
  rw [Junction.command,eq_comm (a:=none),Balanced.optionData] at a
  exact a

end Tandem

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
