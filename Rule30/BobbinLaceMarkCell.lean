import Rule30.BobbinLacePortResult
import Rule30.QueueVetoCompareResult

namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace.Mark
open HiddenTile.Ivy.Fifo (Word line)
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000
set_option Elab.async false

/-! Two 35-record blocks per pair. The positions controlled by
either operand are fixed and disjoint. All four costs agree for
two turns. After that each disagreement shortens the output. -/

def half (a b : Bool) : Word :=
  [false,true,true,true,false,false,false,false,true,true,true,true,
   !a,!b,!b,!b,!b,!b,false,false,false,false,b,b,b,b,b,a,
   false,true,true,false,false,false,false]

def cell (x : Letter) := half x.1 x.2 ++ half x.2 x.1
def changed (x : Letter) : Bool := x.1 ^^ x.2
def errors : Pairs → Nat
  | [] => 0
  | x::xs => (changed x).toNat + errors xs

def middle (x : Letter) := (count 1 (cell x)).ones

def thirds (x : Letter) : Tape :=
  let g := List.replicate 5 (3 : Digit)
  let w := List.replicate 5 (4 : Digit)
  match x with
  | (false,true) => g++w++g
  | (true,false) => g++g++w
  | _ => List.replicate 20 3

def growingGroup : Tape := [1,2,1,2,1,2,1,2,1,2]
def fourths (x : Letter) : Tape := if changed x then growingGroup else []

variable (x : Letter)

theorem lengths : (cell x).length=70 ∧ (cell x).count true=30 := by
  obtain ⟨a,b⟩ := x
  cases a <;> cases b <;> exact ⟨rfl,rfl⟩

theorem atoms : count 1 (cell x)=⟨1,middle x⟩ := by
  obtain ⟨a,b⟩ := x
  cases a <;> cases b <;> rfl

theorem wave :
    send 4 (middle x)=⟨4,thirds x⟩ ∧
    (children (middle x)).length+20*(changed x).toNat=110 := by
  obtain ⟨a,b⟩ := x
  cases a <;> cases b <;> exact ⟨rfl,rfl⟩

theorem round :
    send 4 (thirds x)=⟨4,fourths x⟩ ∧
    (children (thirds x)).length=20+15*(changed x).toNat := by
  obtain ⟨a,b⟩ := x
  cases a <;> cases b <;> exact ⟨rfl,rfl⟩

theorem bound (u : Pairs) : errors u≤u.length ∧ (errors u=0 ↔ same u) := by
  induction u with
  | nil => exact ⟨by decide,iff_of_true rfl rfl⟩
  | cons x u ih =>
    rw [errors,List.length_cons]
    obtain ⟨a,b⟩ := x
    rw [same] at ih ⊢
    cases a <;> cases b <;> simp [changed,ih.2] <;> omega

end Rule30.ForwardLoom.Bobbin.Fifo.Lace.Mark
