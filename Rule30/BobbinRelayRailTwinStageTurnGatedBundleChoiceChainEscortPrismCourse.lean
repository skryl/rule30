import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortPrismHear

/-!
The first split after departure is the next genuine contact.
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

variable {x : Row} {d h i j c k : Nat} {p q : Point} {M : Machine}

theorem branch (p : Point) (t : Dwell.lane h) (k : Nat) :
    Flow.Paths.join (depart p h k) (delta (proceed (way h)))=depart p h (k+1) := by
  have e : delta (proceed (way h))=Flash.wall (21-h) h := by
    rw [Flash.wall,Beacon.stamp]
    apply Prod.ext <;> dsimp only [delta,Tandem.point,proceed] <;> rw [name t] <;> omega
  rw [depart,depart,e,Balanced.associating,Flash.add,Nat.mul_succ,Nat.mul_succ]

theorem atGuard (p : Point) (h k : Nat) :
    Flow.Paths.join (depart p h k) GuardRun.gate=Dwell.point p h k := by
  rw [depart,Dwell.point,Flash.atGate,Balanced.associating]

theorem finish (e : Flow.Paths.join p GuardRun.gate=Flow.Paths.join q GuardRun.gate) :
    p=q := by
  have a := congrArg Prod.fst e
  have b := congrArg Prod.snd e
  dsimp only [Flow.Paths.join] at a b
  exact Prod.ext (Nat.add_right_cancel a) (Nat.add_right_cancel b)

theorem onward (b : 882≤d) (t : Dwell.lane h)
    (a : GuardRun.guard x (Dwell.point p h k)=(true,true)) :
    Leg x d c (.gate (way h)) (depart p h k) (.gate (way h)) (depart p h (k+1)) := by
  have g := (Dwell.bounds t).1
  have e : select d true true (.gate (way h))=some (proceed (way h)) := by
    simp [select,name t,show h≠0 by omega]
  apply transfer b e _ (branch p t k)
  intro s z
  rw [guards x z,atGuard,a]

theorem course (a : 882≤M.d) (s : Supported M) (f : Dwell.ready x M i) (b : i≤j)
    (l : ¬M.done j) :
    let h := Dwell.key M j
    let y := Dwell.origin M.d i j (Dwell.delay M j)
    Path x M.d (bias M.d i) (.gate (way h)) (depart y h (Beacon.skip M.d))
      (.gate (way h)) (Dwell.hit M.d i (M.next j)) := by
  intro h y
  have t := Flash.grows s.1 l
  have z : Beacon.skip M.d≤Dwell.length M.d (M.next j) :=
    Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨r,w⟩ := Nat.exists_eq_add_of_le z
  have e : Dwell.hit M.d i (M.next j)=depart y h (Beacon.skip M.d+r) := by
    apply finish
    rw [atGuard,←w]
    exact (Dwell.land s b l).symm
  rw [e]
  clear e
  have r₁ : Beacon.skip M.d+r≤Dwell.length M.d (M.next j) := Nat.le_of_eq w.symm
  clear w
  induction r with
  | zero => exact .inl ⟨rfl,rfl⟩
  | succ r ih =>
    exact .inr ((ih (by omega)).link
      (onward a (s.2.2 j l).1 (Dwell.silence f s b l (by omega))))

end Escort.Prism

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
