import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPortIncrement

/-! A single common date reads the old value and activates the first
increment before the programmable displacement settles. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 7200
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial.FourBit.Port.Offset

attribute [local irreducible] Rule30.run Ruler.frame
variable {x : Row} {n m : Nat} {a : Bool}

/-- Every raw bit of the old four-digit word survives to the first decision. -/
theorem Window.digits (h : Window x n m a) :
    x (-↑(n+6:Nat))=low m ∧ x (-↑(n+7:Nat))=upper m ∧
    x (-↑(n+9:Nat))=third m ∧ x (-↑(n+12:Nat))=low (m/8) := by
  have g (i : Nat) (l : i<13) (p : 0<i) :
      x (-↑(n+i:Nat))=(result m false).testBit i := by
    have e := congrArg (fun z : Nat => z.testBit i) (rules m a a).2.1
    dsimp only at e
    rw [show (8192:Nat)=2^13 by rfl,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,
      decide_eq_true l,Bool.true_and,Bool.true_and,preset,Nat.testBit_xor] at e
    have u : (1:Nat).testBit i=false := by
      rw [show (1:Nat)=2^0 by rfl,Nat.testBit_two_pow]
      simp [Nat.ne_of_gt p,Nat.ne_of_lt p]
    have d : (if false=a then (0:Nat) else 1).testBit i=false := by split <;> simp [u]
    rw [d,Bool.xor_false] at e
    exact (h.1 i l).trans e
  rw [g 6 (by decide) (by decide),g 7 (by decide) (by decide),
    g 9 (by decide) (by decide),g 12 (by decide) (by decide)]
  exact bits m false

def startAt (d : Nat) (w : List Bool) (j : Nat) :=
  boot d w+(453+lag d (count w j) false+4)

theorem before (d : Nat) (w : List Bool) (j : Nat) (p q : Bool) (s : RingScan.Tape) :
    Window (frame (row d w j p q s) (startAt d w j)) (width d) (count w j) (p&&q) := by
  obtain ⟨e,v⟩ := gated (start d w j p q s)
  rw [e] at v
  obtain ⟨a,b⟩ := convert v
  have h := handover a (by omega) b
  rw [←Ruler.add,←Ruler.add,←Ruler.add,←Nat.add_assoc (origin w) (costT d),
    ←Nat.add_assoc _ _ (date _+4), (encoding _ _ _).2.2] at h
  exact h

theorem simultaneous (d : Nat) (w : List Bool) (j : Nat) (p q : Bool) :
    let x := board d w j p q
    Window (frame x (startAt d w j)) (width d) (count w j) (command w j x) := by
  have u := before d w j p q (fun _ => false)
  let t := startAt d w j
  have e (i : Int) (l : -↑(ray d)≤i) :
      frame (board d w j p q) t i=frame (row d w j p q (fun _ => false)) t i :=
    Ruler.same (fun _ v => if_neg (by omega)) _ _ l
  dsimp only
  rw [(physical d w j p q).1]
  constructor
  · intro i l
    change frame (board d w j p q) t (-↑(width d+i:Nat))=_
    rw [e _ (by unfold ray;omega)]
    exact u.1 i l
  intro i l
  have b := u.2 i l
  have g : i=0 := by simp at l;omega
  subst i
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin] at b ⊢
  rw [e _ (by unfold ray;omega),e _ (by unfold ray;omega)]
  exact b

theorem clock (d : Nat) (w : List Bool) (j : Nat) (a : Bool) :
    startAt d w j=boot d w+457+2552*count w j ∧
    tick d w j a=startAt d w j+(29*copies d+23)*a.toNat := by
  unfold startAt tick lag
  simp
  omega

end Dial.FourBit.Port.Offset
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
