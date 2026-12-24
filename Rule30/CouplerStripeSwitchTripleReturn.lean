import Rule30.CouplerStripeSwitchTripleEvidence
import Rule30.Clock

/-! A full prefix return makes both contacts permanent, including
the two distinct old values on the same physical ray. -/
namespace Rule30.WriteChain.Switch.Triple
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Clock (Returns)

def port (m : Input) := 140+(↑(gap m):Int)

variable {m : Input} {u v t : Nat} {b : Bool}

theorem remote (m : Input) (u v : Nat) (l : u%7=v%7) (i : Int) (e : i≤139) :
    ray (field m) u i=ray (field m) v i := by
  rw [(given m).after u _ e,(given m).after v _ e,evolves,evolves,bit,bit,l]

theorem cycle (m : Input) : Returns (field m) 388 294 14 := by
  intro i l
  by_cases p : i≤139
  · exact remote m _ _ (by decide) i p
  let j := (i-140).toNat
  have a := congrArg (fun n : Nat => n.testBit j) (seen m).back
  dsimp only at a
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,
    decide_eq_true (show j<249 by unfold j;omega),Bool.true_and,Bool.true_and,
    ←actual,←actual,show (140:Int)+↑j=i by unfold j;omega] at a
  exact a

theorem Contact.every (a : Contact m t b) (l : 294≤t) (n : Nat) :
    Contact m (t+14*n) b := by
  have h := ((cycle m).later l).times n
  refine ⟨?_,?_,?_⟩
  · rw [h 281 (by decide),h 282 (by decide),a.issue]
  · rw [h 283 (by decide),a.value]
  rw [h 284 (by decide),a.clear]

theorem contacts (m : Input) (n : Nat) :
    Contact m (296+14*n) (prior m) ∧ Contact m (300+14*n) (!prior m) :=
  ⟨(seen m).one.every (by decide) n,(seen m).two.every (by decide) n⟩

theorem range (m : Input) : 197≤port m ∧ port m≤388 := by
  unfold port gap
  split
  · decide
  split
  · decide
  split <;> decide

theorem mismatches (m : Input) (j : Nat) (v : j≤gap m) :
    (ray (field m) 301 (140+↑j) ^^ ray (field m) 294 (140+↑j))=decide (gap m=j) := by
  have z := congrArg (fun n : Nat => n.testBit j) (seen m).diff
  dsimp only at z
  rw [Nat.testBit_mod_two_pow,decide_eq_true (show j<gap m+1 by omega),
    Bool.true_and,Nat.testBit_xor,Nat.testBit_two_pow,←actual,←actual] at z
  exact z

theorem firstBreak (m : Input) : Break (field m) (port m) 294 := by
  constructor
  · intro i l
    by_cases e : i≤139
    · exact remote m _ _ (by decide) i e
    let j := (i-140).toNat
    have a : j<gap m := by unfold j;unfold port at l;omega
    have z := mismatches m j (by omega)
    rw [decide_eq_false (by omega),show (140:Int)+↑j=i by unfold j;omega] at z
    exact (show ∀a b : Bool,(a ^^ b)=false → a=b by decide) _ _ z
  have z := mismatches m _ (Nat.le_refl _)
  rw [decide_eq_true rfl] at z
  exact (show ∀a b : Bool,(a ^^ b)=true → a≠b by decide) _ _ z

end Rule30.WriteChain.Switch.Triple
