import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPortCommon

/-! A common-date increment. The isolated raw command, keeping every
other actual cell intact, controls two low bits and two later gates. -/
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
set_option maxHeartbeats 4600000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial.FourBit.Port.Offset

attribute [local irreducible] Rule30.run Ruler.frame
open Growth.Range (readCell pack)
open Rule30.Succinct.Charge.Check (fromStrip extract)
variable {x : Row} {n m : Nat} {a : Bool}

def set (x : Row) (n : Nat) (c : Bool) := HiddenTile.Relay.put x (-↑n) c
def preset (m : Nat) (a c : Bool) := packet m a ^^^ (if a=c then 0 else 1)
def probeCell (m : Nat) (a c : Bool) (t i : Nat) :=
  let s := Rings.next (edge a) (preset m a c)
  readCell (Rule30.Succinct.Charge.Check.evolve (pack s 11) t) i
def toggle (m : Nat) (c : Bool) := third m ^^ (low m && !c)
def carry (m : Nat) (c : Bool) :=
  (!upper m || !(low m || third m)) || (!c && decide (m%8=7))
def raw (b : Bool) := (b,!b)
def Rules (m : Nat) (a c : Bool) :=
  (packet m a).testBit 0=a ∧
  packet m a%8192=preset m false a%8192 ∧
  probeCell m a c 3 6=raw (low (m+c.toNat)) ∧
  probeCell m a c 3 7=raw (!upper (m+c.toNat)) ∧
  probeCell m a c 5 9=raw (toggle m c) ∧
  probeCell m a c 5 11=raw (carry m c)

theorem table : ∀m : Fin 16,∀a c : Bool,Rules m.val a c := by
  unfold Rules
  decide +kernel

theorem rules (m : Nat) (a c : Bool) : Rules m a c := by
  have b (v : Bool) : packet (m%16) v=packet m v := by
    unfold packet base phase pass
    rw [show (120*(m%16)+120*Bool.toNat false)%128=(120*m+120*Bool.toNat false)%128 by omega]
  have e := table ⟨m%16,by omega⟩ a c
  dsimp only [Rules,probeCell,preset,toggle,carry] at e ⊢
  rw [b,b,show low (m%16+c.toNat)=low (m+c.toNat) by unfold low;congr 2;omega,
    show upper (m%16+c.toNat)=upper (m+c.toNat) by unfold upper low;congr 2;omega,
    show low (m%16)=low m by unfold low;congr 2;omega,
    show upper (m%16)=upper m by unfold upper low;congr 2;omega,
    show third (m%16)=third m by unfold third low;congr 2;omega,
    show (m%16)%8=m%8 by omega] at e
  exact e

theorem Window.input (h : Window x n m a) : x (-↑n)=a :=
  (h.1 0 (by decide)).trans (rules m a a).1

theorem Window.changed (h : Window x n m a) (c : Bool) :
    Strip (frame (set x n c) 1) n 13 (Rings.next (edge a) (preset m a c)) := by
  apply Strip.step
  · intro i l
    change set x n c (-↑(n+i:Nat))=(preset m a c).testBit i
    rw [set,HiddenTile.Relay.put,preset,Nat.testBit_xor]
    by_cases e : i=0
    · subst i
      rw [if_pos (by omega),(rules m a c).1]
      cases a <;> cases c <;> decide
    have z : (1:Nat).testBit i=false := by
      rw [show (1:Nat)=2^0 by rfl,Nat.testBit_two_pow]
      simp [e,Ne.symm e]
    have u : x (-↑(n+i:Nat))=(packet m a).testBit i := h.1 i l
    rw [if_neg (by omega),u]
    split <;> simp [z]
  have b : trit x n 0=edge a := h.2 0 (by simp)
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin] at b ⊢
  rw [set,HiddenTile.Relay.put,if_neg (by omega),HiddenTile.Relay.put,if_neg (by omega)]
  exact b

def Uses (x : Row) (n m : Nat) (c : Bool) :=
  frame x 4 (-↑(n+6:Nat))=low (m+c.toNat) ∧
  frame x 4 (-↑(n+7:Nat))=(!upper (m+c.toNat)) ∧
  frame x 6 (-↑(n+9:Nat))=toggle m c ∧
  frame x 6 (-↑(n+11:Nat))=carry m c

theorem Window.force (h : Window x n m a) (c : Bool) : Uses (set x n c) n m c := by
  have b := fromStrip (m:=11) (h.changed c)
  have e := (rules m a c).2.2
  have v (t i : Nat) (l : i<13) (p : Bool) (u : probeCell m a c t i=raw p) :
      frame (set x n c) (1+t) (-↑(n+i:Nat))=p := by
    rw [Ruler.add,show -↑(n+i:Nat)=(-↑n-↑i:Int) by omega]
    rw [Ruler.frame]
    exact extract b t i l _ u
  exact ⟨v 3 6 (by decide) _ e.1,v 3 7 (by decide) _ e.2.1,
    v 5 9 (by decide) _ e.2.2.1,v 5 11 (by decide) _ e.2.2.2⟩

theorem Window.live (h : Window x n m a) : Uses x n m a := by
  have d : set x n a=x := by
    funext i
    rw [set,HiddenTile.Relay.put]
    split
    · subst i;exact h.input.symm
    rfl
  exact d ▸ h.force a

end Dial.FourBit.Port.Offset
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
