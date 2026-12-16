import Rule30.CopperGuardHarborBayResult

/-! Exactly eight of the nine possible two-state operations occur.
Five literal program bits and two fixed bits suffice to select any
of the eight when the remaining eastern half is arbitrary. -/
namespace Rule30.Copper.GuardHarbor
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick.Decade (ground packed clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x : Row} {a : Int} {d p t s : Nat}


open Quick.Decade (row round)
namespace Bay
variable {y : Row} {z k n v : Nat} {b c : Bool} {u : Option Bool}

variable {v' : Option Bool}

def select : Option Bool → Option Bool → Nat
  | some false,some false => 0
  | some false,some true => 3
  | some false,none => 1
  | some true,some false => 18
  | some true,some true => 22
  | some true,none => 14
  | none,some false => 2
  | none,some true => 6
  | none,none => 0

def printed (x : Row) (u v : Option Bool) :=
  word x 11 5=select u v ∧ x 16=true ∧ x 17=false

theorem small (u v : Option Bool) : select u v<32 := by
  cases u with
  | none => cases v with
    | none => decide
    | some a => cases a <;> decide
  | some a =>
    cases v with
    | none => cases a <;> decide
    | some b => cases a <;> cases b <;> decide

theorem menu (u v : Option Bool) (h : u≠none ∨ v≠none) :
    ∀d : Fin 4,∀b : Bool,
      command (select u v+32+128*d.val) b=if b then v else u := by
  cases u with
  | none => cases v with
    | none => simp at h
    | some a => cases a <;> decide +kernel
  | some a =>
    cases v with
    | none => cases a <;> decide +kernel
    | some b => cases a <;> cases b <;> decide +kernel

theorem printed.exact (p : printed x u v') (h : u≠none ∨ v'≠none) (b : Bool) :
    command (operand x) b=if b then v' else u := by
  have e : operand x=select u v'+32+128*word x 18 2 := by
    rw [operand,show 9=7+2 by decide,join]
    change word x 11 7+128*word x 18 2=_
    rw [show 7=5+2 by decide,join,p.1]
    change select u v'+32*word x 16 2+128*word x 18 2=_
    rw [show word x 16 2=1 by simp [word,p.2.1,p.2.2]]
  rw [e]
  exact menu u v' h ⟨word x 18 2,short x 18 2⟩ b

theorem Ready.selects (r : Ready x) (p : printed x u v') (h : u≠none ∨ v'≠none) :
    word (run x 10) 1 10=encode (if x 10 then v' else u) := by
  rw [r.write,p.exact h]

theorem notBoth (x : Row) :
    command (operand x) false≠none ∨ command (operand x) true≠none := by
  have all : ∀r : Fin 512,command r.val false≠none ∨ command r.val true≠none := by
    decide +kernel
  exact all ⟨operand x,short _ 11 9⟩

theorem ninth :
    command 6 false=none ∧ command 262 false=some true ∧ 6%256=262%256 := by
  decide +kernel

end Bay

end Rule30.Copper.GuardHarbor
