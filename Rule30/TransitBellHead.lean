import Rule30.TransitBellViews
import Rule30.TransitBellCrop
import Rule30.CompassBellExample

/-!
For Bell the six-row sets reveal exactly the first gate label.
Seven rows additionally count the false inputs in the next
phase and second tape symbol, using zero when the symbol is absent. On an empty tape
the additional reading is the bottom two bits of the payload.
-/
namespace Rule30.Transit.Stride.Chime
open Rotor.Front.Pair.Compass
open ForwardSlice (lag)
open Plan (Target)
open Pulse (Word)
open Bell (launch label armed)
open Queue.Filter (Mark)

def key (p : Target) (w : Word) := label (armed p 0) w.head?

def hint (a : Bool) : Option Bool → Nat
  | none => 0
  | some b => (!a).toNat+(!b).toNat

def extra (p : Target) (z : Nat) : Word → Nat
  | [] => z%4
  | _::v => hint (armed p 1) v.head?

def shade (k : Nat) := if k=1 ∨ k=4 then 7 else if k=3 then 1 else 5

theorem shortExtra (p : Target) (z : Nat) (w : Word) : extra p z w<4 := by
  cases w with
  | nil => rw [extra]; omega
  | cons b v =>
    rw [extra]
    cases a : v.head? with
    | none => rw [hint]; decide
    | some h => cases h <;> cases armed p 1 <;> decide

theorem parity (p : Target) (z : Nat) (w : Word) : launch p z 0 w%2=1 := by
  have f := (Bell.shape p z 0 w).2
  simp only [launch,Bell.unit,Nat.mul_zero,Nat.pow_zero,Nat.one_mul]
  omega

theorem fine (p : Target) (z : Nat) (w : Word) :
    launch p z 0 w%8=(shade (key p w)+2*extra p z w)%8 := by
  cases w with
  | nil =>
    have a : shade (key p [])=5 := rfl
    simp only [a,launch,Bell.unit,Nat.mul_zero,Nat.pow_zero,Nat.one_mul,Bell.body,
      Bell.terminal,extra]
    omega
  | cons b v =>
    have h := Bell.small p 0 b v.head?
    have c : (64-Bell.cost p 0 b v.head?)%8=(shade (key p (b::v))+2*extra p z (b::v))%8 := by
      rw [Bell.cost,key,List.head?_cons,extra,show 0+1=1 by decide]
      cases v.head? with
      | none => cases b <;> cases armed p 0 <;> cases armed p 1 <;> decide
      | some a => cases b <;> cases a <;> cases armed p 0 <;> cases armed p 1 <;> decide
    rw [←c]
    simp only [launch,Bell.unit,Nat.mul_zero,Nat.pow_zero,Nat.one_mul,Bell.body,Bell.digit]
    omega

variable (p q : Target) (z y : Nat) (w v : Word) {m : Nat}

theorem sixKeys (d : m ∣ 832) :
    views lag 0 m 6 ((Bell.code p z).row w)=views lag 0 m 6 ((Bell.code q y).row v) ↔
      key p w=key q v := by
  rw [Bell.encoded,Bell.encoded,Bell.row,Bell.row,six _ _ d,key,key,
    ←Bell.residue p z,←Bell.residue q y]
  have := parity p z w
  have := parity q y v
  omega

theorem sevenKeys (d : m ∣ 3328) :
    views lag 0 m 7 ((Bell.code p z).row w)=views lag 0 m 7 ((Bell.code q y).row v) ↔
      key p w=key q v ∧ extra p z w=extra q y v := by
  rw [Bell.encoded,Bell.encoded,Bell.row,Bell.row,seven _ _ d]
  have a : launch p z 0 w%13=key p w := Bell.residue ..
  have b : launch q y 0 v%13=key q v := Bell.residue ..
  have c := fine p z w
  have h := fine q y v
  have e := shortExtra p z w
  have f := shortExtra q y v
  by_cases g : key p w=key q v
  · rw [g] at c;omega
  omega

theorem twin (z : Nat) :
    Mark Bell.four [false,true] ∧ ¬Mark Bell.four [false] ∧
    views lag 0 3328 7 ((Bell.code Bell.four z).row [false,true])=
      views lag 0 3328 7 ((Bell.code Bell.four z).row [false]) := by
  refine ⟨⟨1,rfl,rfl⟩,Queue.Filter.zero_quiet _ 1,?_⟩
  rw [sevenKeys _ _ _ _ _ _ (by decide)]
  exact ⟨rfl,rfl⟩

theorem change (z : Nat) :
    views lag 0 832 6 ((Bell.code Bell.four z).row [false,false])=
      views lag 0 832 6 ((Bell.code Bell.four z).row [false]) ∧
    views lag 0 1 7 ((Bell.code Bell.four z).row [false,false])≠
      views lag 0 1 7 ((Bell.code Bell.four z).row [false]) := by
  rw [sixKeys _ _ _ _ _ _ (by decide),ne_eq,sevenKeys _ _ _ _ _ _ (by decide)]
  refine ⟨rfl,fun e => ?_⟩
  exact Nat.noConfusion (show 1=0 from e.2)

end Rule30.Transit.Stride.Chime
