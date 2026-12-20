import Rule30.BobbinRelayRailTwentyThreeGateControl
import Rule30.BobbinRelayRailTwentyThreeGateWire

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Gate
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
open Switch
open Transit.Panel (Matches)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 512

/-!
A generated command changes the sensitivity of the next physical
output. The comparison between the two possible payloads is used
to prove the operation of the gate. One input executes one run.
-/

attribute [local irreducible] edge far

theorem increasing (k m : Nat) : 23*k<tick k m ∧ tick k m<tick k (m+1) := by
  have e := delayed k
  have p : 0<period k := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  rw [tick,tick,Nat.mul_succ]
  omega

def First (k r s t : Nat) : Prop :=
  23*k<t ∧ signal k r t≠signal k s t ∧
    responds k r t=responds k s t ∧ responds k r (t+1)≠responds k s (t+1) ∧
    ∀u<t,signal k r u=signal k s u ∧ responds k r u=responds k s u

theorem before (k r s n : Nat) :
    ((∀u<n,signal k r u=signal k s u ∧ responds k r u=responds k s u) ∧
      responds k r n=responds k s n) ∨ ∃ t<n, First k r s t := by
  induction n with
  | zero =>
    left
    refine ⟨fun u h => False.elim (by omega),?_⟩
    rw [show 0=46*0 by rfl,responds,responds,quiet _ _ _ _ (by omega),quiet _ _ _ _ (by omega),
      quiet _ _ _ _ (by omega),quiet _ _ _ _ (by omega)]
  | succ n ih =>
    rcases ih with ⟨h,e⟩|⟨t,l,w⟩
    · by_cases p : signal k r n=signal k s n
      · left
        refine ⟨?_,by rw [command,command,e,p]⟩
        intro u g
        by_cases z : u=n
        · exact z ▸ And.intro p e
        exact h _ (by omega)
      right
      refine ⟨n,by omega,?_,p,e,?_,h⟩
      · exact Nat.lt_of_not_le fun q => p ((same_before q).trans (same_before q).symm)
      rw [command,command,e]
      exact (by decide : ∀ x y z : Bool, y≠z → (x ^^ !y)≠(x ^^ !z)) _ _ _ p
    exact Or.inr ⟨t,by omega,w⟩

theorem trigger (k : Nat) :
    ∃ t<tick k 0, First k (edge k) (edge k+1) t := by
  rw [tick,Nat.mul_zero,Nat.add_zero]
  rcases before k (edge k) (edge k+1) (46*event k) with ⟨_,e⟩|h
  · have q : sensitive k (edge k+1) (event k)=true := (found k).1
    rw [sensitive] at q
    rw [responds,responds,closed,Bool.xor_self,q] at e
    contradiction
  exact h

/-- Diagnostic only. The natural trigger and output require no edit. -/
def replaceCommand (x : Row) (c : Bool) : Row := fun j => if j= -4 then c else x j

theorem command_effect (k r t : Nat) (b c : Bool) :
    let y := frame (raw k r b) t
    frame (replaceCommand y c) 1 (-6)=
      (value k r b t ^^ ((frame (raw k r false) t (-5) ^^ b) || c)) := by
  dsimp only
  change localRule (frame (raw k r b) t (-6)) (frame (raw k r b) t (-5)) c=_
  rw [operand]
  rfl

theorem effect (k r t : Nat) (b : Bool) :
    let y := frame (raw k r b) t
    frame (replaceCommand y (!signal k r t)) 1 (-6)≠value k r b (t+1) ↔
      frame (raw k r false) t (-5)=b := by
  dsimp only
  rw [command_effect,write]
  exact (by decide : ∀ x a b c : Bool,
    (x ^^ ((a ^^ b) || !c))≠(x ^^ ((a ^^ b) || c)) ↔ a=b) _ _ _ _

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Gate
