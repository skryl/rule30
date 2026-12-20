import Rule30.GridRevisitMajorityTreeControl

/-!
The address spacing grows at most quartically in the number of explicitly supplied leaves. This bound covers the full orbit support and last observation, with no assumption on which leaf is selected.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Visit Visit.Quad.Pulse.Beat.Toggle.Meet.Lane Echo
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

open Twin.Stage
open Field.Pair.Trio
open Field.Pair.Trio.Logic
set_option exponentiation.threshold 2048

namespace Signed

variable {x s : Tape} {w : Tape → Tape} {n i j k : Nat} {b neg a : Bool}

namespace Lookup
variable {p v : List Op} {u : Input} {m c : Nat}
variable {d e : Input}

namespace Station

namespace Tree
variable {α β γ : Nat}

variable {r l y : Program} {f : Wire} {z : Bool}

variable {t : List Nat} {fml : Nat → Program}

variable {path : List Nat}

def leaves : List Nat → Nat
  | [] => 1
  | m::t => (m+1)*leaves t

theorem capacity (t : List Nat) : inputs t+1 = 3*leaves t := by
  induction t with
  | nil => rfl
  | cons m t h =>
    rw [inputs,leaves,Nat.mul_left_comm 3,←h,Nat.mul_add (m+1)]
    omega

private theorem factor (m : Nat) : 13*m+1≤(m+1)^4 := by
  by_cases y : m=0
  · subst m;decide
  have h : 1≤m := by omega
  have e := Nat.mul_le_mul_right m h
  have f := Nat.mul_le_mul_right (m*m) h
  have g := Nat.mul_le_mul_right (m*(m*m)) h
  simp only [Nat.one_mul] at e f g
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one,Nat.mul_assoc]
  omega

theorem polynomial (t : List Nat) : size t≤lag t ∧ lag t+1 ≤ 27*(leaves t)^4 := by
  refine ⟨(bounds t).2.1,?_⟩
  induction t with
  | nil => decide
  | cons m t h =>
    rw [lag,leaves,Nat.mul_pow,Nat.mul_left_comm 27,
      show 13*(m*(Tree.lag t+1))+Tree.lag t+1=(13*m+1)*(Tree.lag t+1) by
        rw [Nat.add_mul,Nat.mul_assoc];omega]
    exact Nat.mul_le_mul (factor m) h

theorem time (a : Allowed t path) : date t path+340 ≤ 246*size t := by
  have h := timing a
  unfold date moment
  omega

theorem outside (t : List Nat) (u : Input) (i : Int)
    (h : i< -↑(Script.date (size t))-origin (size t) (lead t) ∨
          ↑(Script.center (size t))-origin (size t) (lead t)<i) :
    board t u i=false := by
  rw [board,layout,HiddenTile.Fir.view]
  apply Script.outside
  rw [opLength,length]
  omega

end Tree
end Station
end Lookup
end Signed

end Rule30.Grid.Revisit.Majority
