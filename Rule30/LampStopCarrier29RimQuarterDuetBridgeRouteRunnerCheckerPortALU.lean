import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPortFork
import Rule30.SuccinctBalanceCheckField

/-! Two operations on the fourth digit selected by a physical command
which survives the addition. The input cone is only thirteen cells. -/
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
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial.FourBit.Port

open Growth.Range (readCell pack)
open Rule30.Succinct.Charge.Check (covers extract)
namespace ALU
variable {x : Row} {u : Int} {m : Nat} {a : Bool}

/-- Two operations on the high digit. The supplied control is the
positive interpretation of an active-low physical bit. -/
def first (z : Nat) (c : Bool) :=
  low (z/8) ^^ (decide (z%8≠7) && (c || decide (z%8≠0)))

def second (z : Nat) (c : Bool) :=
  low (z/8) ^^ (decide (z%8=6) || (c && decide (z%8=5)))

def word (m : Nat) (a c : Bool) := result m a ^^^ (if a=c then 0 else 8)
def cell (w t : Nat) := readCell (Rule30.Succinct.Charge.Check.evolve (pack w 11) t) 12

theorem table : ∀m : Fin 16,∀a c : Bool,
    let z := m.val+a.toNat
    (result m.val a).testBit 3=(!a) ∧
    cell (word m.val a c) 5=(first z c,!first z c) ∧
    cell (word m.val a c) 6=(second z c,!second z c) := by decide +kernel

theorem verified (m : Nat) (a c : Bool) :
    let z := m+a.toNat
    (result m a).testBit 3=(!a) ∧
    cell (word m a c) 5=(first z c,!first z c) ∧
    cell (word m a c) 6=(second z c,!second z c) := by
  have h := table ⟨m%16,by omega⟩ a c
  have e : result (m%16) a=result m a := by
    unfold result base phase pass
    rw [show (120*(m%16)+120*a.toNat)%128=(120*m+120*a.toNat)%128 by omega]
  dsimp only [first,second,word] at h ⊢
  rw [e,show (m%16+a.toNat)%8=(m+a.toNat)%8 by omega,
    show low ((m%16+a.toNat)/8)=low ((m+a.toNat)/8) by unfold low;congr 2;omega] at h
  exact h

def Bus (x : Row) (u : Int) (m : Nat) (a : Bool) :=
  ∀i : Nat,i<13 → x (u+12-↑i)=(result m a).testBit i

def wire (x : Row) (u : Int) (c : Bool) :=
  HiddenTile.Relay.put x (u+9) (!c)

theorem Bus.input (h : Bus x u m a) : x (u+9)=(!a) := by
  rw [show u+9=u+12-↑(3:Nat) by omega,h 3 (by decide)]
  exact (verified m a a).1

theorem Bus.changed (h : Bus x u m a) (c : Bool) :
    covers (wire x u c) (u+12) 13 (pack (word m a c) 11) := by
  intro i l
  have e : wire x u c (u+12-↑i)=(word m a c).testBit i := by
    rw [wire,HiddenTile.Relay.put,word,Nat.testBit_xor]
    by_cases g : i=3
    · subst i
      rw [if_pos (by omega),(verified m a c).1]
      cases a <;> cases c <;> decide
    rw [if_neg (by omega),h i l]
    have d : (8:Nat).testBit i=false := by
      rw [show (8:Nat)=2^3 by rfl,Nat.testBit_two_pow]
      simp [g,Ne.symm g]
    split <;> simp [d]
  rw [e]
  have d : (8191:Nat).testBit i=true := by
    rw [show (8191:Nat)=2^13-1 by rfl,Nat.testBit_two_pow_sub_one];simp [l]
  simp [Growth.fits,readCell,pack,d]

theorem Bus.drive (h : Bus x u m a) (c : Bool) :
    let z := m+a.toNat
    let y := wire x u c
    run y 5 (u+5)=first z c ∧ run y 6 (u+6)=second z c := by
  have v := (verified m a c).2
  have d := h.changed c
  have f := extract d 5 12 (by decide) _ v.1
  have g := extract d 6 12 (by decide) _ v.2
  rw [show u+12-↑(12:Nat)=u by omega] at f g
  exact ⟨f,g⟩

theorem Bus.live (h : Bus x u m a) :
    let z := m+a.toNat
    x (u+9)=(!a) ∧ run x 5 (u+5)=first z a ∧ run x 6 (u+6)=second z a := by
  have e : wire x u a=x := by
    funext i
    rw [wire,HiddenTile.Relay.put]
    split
    · subst i;exact h.input.symm
    rfl
  have g := h.drive a
  dsimp only at g
  rw [e] at g
  exact ⟨h.input,g⟩

end ALU

end Dial.FourBit.Port
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
