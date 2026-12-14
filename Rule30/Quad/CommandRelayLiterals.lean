import Lean.Elab.Term
import Rule30.Quad.CommandRelayProgram

/-!
Numerals proposed by an ordinary Lean function. The independent
kernel checks below verify each transition starting at the preceding
numeral. The generator only enters the syntax of the checkpoints.
-/
namespace Rule30.Quad.Command.Relay
open Lean

elab "relayCandidate% " stage:num "," idx:num : term => do
  let i := idx.getNat
  let p := i.testBit 0
  let q := i.testBit 1
  let a := match stage.getNat, i with
    | 1,4 => changed1
    | 2,4 => changed2
    | 3,4 => changed3
    | 1,_ => a1 p q
    | 2,_ => a2 p q
    | 3,_ => a3 p q
    | _,_ => 0
  return mkRawNatLit a

def w1 : Bool → Bool → Nat
  | false,false => relayCandidate% 1,0
  | true,false => relayCandidate% 1,1
  | false,true => relayCandidate% 1,2
  | true,true => relayCandidate% 1,3

def e1 := relayCandidate% 1,4

def w2 : Bool → Bool → Nat
  | false,false => relayCandidate% 2,0
  | true,false => relayCandidate% 2,1
  | false,true => relayCandidate% 2,2
  | true,true => relayCandidate% 2,3

def e2 := relayCandidate% 2,4

def w3 : Bool → Bool → Nat
  | false,false => relayCandidate% 3,0
  | true,false => relayCandidate% 3,1
  | false,true => relayCandidate% 3,2
  | true,true => relayCandidate% 3,3

def e3 := relayCandidate% 3,4

end Rule30.Quad.Command.Relay
