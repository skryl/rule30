import Rule30.PeriodicChannel

/-!
A four-phase register with the same ordinary trit prefix at all phases.
A packet tests equality to phase 2. The expanded trit answer can be
written back, and controls the duration of a conditional write.
-/
namespace Rule30.ClockFour
open Packet Channel
abbrev Phase := Fin 4

def clock (q : Phase) : Word := ⟨230,match q with
  | 0 => 0x34febbb7faf38496394088ceb8cf8662bc84c96765f5d078a7cca78710
  | 1 => 0x2e63c7d53e0c106b781a94bd5e9e3d08e66ec96765f5d078a7cca78710
  | 2 => 0x261f4e0a416b54c69233075f6bf8662bc84c96765f5d078a7cca78710
  | 3 => 0x3926b4b579d99b9877c599fd98ea3d08e66ec96765f5d078a7cca78710⟩

def result : Bool → Word
  | false => ⟨70,0x1d073e6ad66f459210⟩
  | true => ⟨80,0x9f2a11430cb136528710⟩

def read : Token where
  len := 1182
  data := 0x3f1c40710fc7101c43f1c43f1c43f1c407101c43f1c407101c43f1c43f1c407101c407101c407101c43f1c43f1c40710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc7101c40710fc7101c43f1c43f1c40710fc710fc7101c43f1c43f1c407101c43f1c40710fc7101c43f1c43f1c43f1c43f1c43f1c43f1c43f1c43f1c40710fc710fc710
  phase := fun _ => 1
  safe := by decide +kernel

def write : Token where
  len := 1404
  data := 0x1c43f1c43f1c43f1c40710fc710fc710fc710fc710fc710fc7101c43f1c407101c40710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710
  phase := fun _ => 3
  safe := by decide +kernel

def conditional : Token where
  len := 1326
  data := 0x7101c43f1c40710fc7101c43f1c43f1c43f1c43f1c40710fc7101c43f1c407101c40710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710fc710
  phase := fun _ => 0
  safe := by decide +kernel

def advance (q : Phase) (n : Nat) : Phase := ⟨(q.val+n)%4, by omega⟩
def yes (q : Phase) : Bool := decide (q = 2)
def even (b : Bool) : Phase := if b then 2 else 0

theorem bits : ∀ q, (clock q).data.testBit 89 = q.val.testBit 0 ∧
    (clock q).data.testBit 125 = q.val.testBit 1 ∧
    agree 16 (clock q).data (trit.state 1) = true := by decide +kernel

theorem output : ∀ b, agree 16 (result b).data (trit.state (if b then 1 else 0)) = true ∧
    (result b).data.testBit 8 = b ∧
    (clock (even b)).data.testBit 124 = b := by decide +kernel

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

theorem inc_ok : ∀ q, Fits spacer (clock q) (clock (advance q 1)) 1 :=
  by decide +kernel

theorem read_ok : ∀ q, Fits read (clock q) (result (yes q)) 76 :=
  by decide +kernel

theorem write_ok : ∀ b, Fits write (result b) (clock (even b)) 72 :=
  by decide +kernel

theorem branch_ok : ∀ b, Fits conditional (result b)
    (clock (if b then 2 else 1)) (if b then 69 else 67) :=
  by decide +kernel

theorem edit_ok : ∀ b, Fits read ((clock (even b)).flip 124) (result (!b)) 76 :=
  by decide +kernel

end Rule30.ClockFour
