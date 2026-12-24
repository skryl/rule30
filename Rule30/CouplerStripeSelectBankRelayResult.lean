import Rule30.CouplerStripeSelectBankRelayMerge
import Rule30.CouplerStripeSelectBankRelayCompile

/-! The first transfer computes an AND and an equality bit.
The next incoming tap is determined by the third operand and that
same AND value. The final write toggles the third operand under OR.
All three input choices can be prescribed using a finite patch. -/
namespace Rule30.WriteChain.Select.Bank.Relay
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Gate (Op)

attribute [local irreducible] Carrier.ray Select.Bank.lag polarity handoff

variable {x : Row} {t : Nat} {a b c : Bool}

theorem truth (a b c : Bool) :
    (a ^^ !b)=carry a b ∧ (carry a b ^^ old a b c)=answer a b c := by
  decide +revert +kernel

theorem combine (r : Route x t a b c) :
    memory x 118 (t+46)=(a && b,!a) ∧
    ray x (t+45) 118=carry a b ∧
    ray x (t+receive a) 214124=(!c ^^ ray x (t+47) 121) ∧
    ray x (t+receive a+1) 214124=answer a b c := by
  obtain ⟨p,d,_⟩ := physical r.early
  rw [Bool.not_not] at d
  have k : ray x (t+47) 121=(a && b) := congrArg Prod.fst d
  have e : ray x (t+first a+107002) 214124=old a b c := r.late.gate.values.2.1
  have y : ray x (t+first a+107002+1) 214124=answer a b c :=
    (physical r.late).1.trans (truth _ _ _).2
  rw [Nat.add_assoc t] at e y
  refine ⟨d,p.trans (truth a b c).1,?_,y⟩
  rw [k]
  exact e

def input (xs : List Op) (a b : Bool) := pin (correct xs (polarity xs a b)) 2

theorem oneSite (xs : List Op) (a b : Bool) :
    (∀z,Command (build xs a b z) (input xs a b) z) ∧
      (∀j,j≠input xs a b → build xs a b false j=build xs a b true j) ∧
      ∀z (j : Int),(j≤ -28*Int.ofNat (handoff xs) → build xs a b z j=Carrier.background j) ∧
        (input xs a b+1<j → build xs a b z j=false) := by
  refine ⟨fun _ => Select.Bank.initial _ _ _ _,fun _ h => Select.Bank.fixed _ _ _ _ h,?_⟩
  intro z j
  have e := finite (correct xs (polarity xs a b)) 2 (lowerBits xs a b) z j
  rw [equalTime] at e
  exact e

theorem computed (xs : List Op) (a b z : Bool) (k : Nat) :
    Route (build xs a b z) (startAt xs+31+32*k) a b (Gate.follow xs z) := by
  obtain ⟨l,_,p⟩ := alignedStart xs
  exact returns (third (initial _ _ _ _)) l p (prepared _ _ _ _) k

theorem answerAt (xs : List Op) (a b z : Bool) (k : Nat) :
    let t := startAt xs+31+32*k
    let x := build xs a b z
    let q := Gate.follow xs z ^^ (a || b)
    ray x (t+receive a+1) 214124=q ∧
      Command (ray x (t+second a b+2)) 214128 q := by
  have h := computed xs a b z k
  exact ⟨(combine h).2.2.2,h.final.2.1.2.1⟩

end Rule30.WriteChain.Select.Bank.Relay
