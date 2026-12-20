import Rule30.LampStopQuintWakeAct

/-!
A command arrives from the west and interacts with a previously
running two-bit register. Only sites −23 through +4 near the point
of contact can differ from the unmodified state. The meeting is
certified for every possible eastern tail.
-/
namespace Rule30.LampStop.Quint.Wake.Meet
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 20000

variable {x y : Row} {b c : Bool} {i : Index} {m t r : Nat} {j : Int}
open Act (Op eval)

def plate (g : Op) : Nat :=
  match g.val with
  | 0 => 0x2044
  | 1 => 0x19066
  | 2 => 0x3296
  | 3 => 0x9eb8
  | 4 => 0xffe66
  | 5 => 0x3c334b0
  | 6 => 0x55048
  | 7 => 0x3ac96
  | 8 => 0x24fdc
  | 9 => 0x0
  | 10 => 0x1bafdc
  | 11 => 0x30fdc
  | 12 => 0x7448
  | 13 => 0x5b448
  | 14 => 0x9386
  | _ => 0x24d6

def controlled : Nat := 0x1b645e0
def full (v : Nat) (b c : Bool) :=
  (add (mark b c))%2^320 ^^^ (v <<< 37)
def first (g : Op) (b : Bool) := if g=9 then b else true
def second (g : Op) (b c : Bool) := if g=9 then c else eval g b c
abbrev works (v : Nat) (b c d e : Bool) :=
  travel (60+span d e) (add (mark d e)) 16 320 (full v b c)=true
def correct (g : Op) := ∀b c,works (plate g) b c (first g b) (second g b c)

private theorem op0 : correct 0 := by unfold correct; decide +kernel
private theorem op1 : correct 1 := by unfold correct; decide +kernel
private theorem op2 : correct 2 := by unfold correct; decide +kernel
private theorem op3 : correct 3 := by unfold correct; decide +kernel
private theorem op4 : correct 4 := by unfold correct; decide +kernel
private theorem op5 : correct 5 := by unfold correct; decide +kernel
private theorem op6 : correct 6 := by unfold correct; decide +kernel
private theorem op7 : correct 7 := by unfold correct; decide +kernel
private theorem op8 : correct 8 := by unfold correct; decide +kernel
private theorem op9 : correct 9 := by unfold correct; decide +kernel
private theorem op10 : correct 10 := by unfold correct; decide +kernel
private theorem op11 : correct 11 := by unfold correct; decide +kernel
private theorem op12 : correct 12 := by unfold correct; decide +kernel
private theorem op13 : correct 13 := by unfold correct; decide +kernel
private theorem op14 : correct 14 := by unfold correct; decide +kernel
private theorem op15 : correct 15 := by unfold correct; decide +kernel

theorem table (g : Op) : correct g := by
  obtain ⟨n,h⟩ := g
  match n,h with
  | 0,_ => exact op0
  | 1,_ => exact op1
  | 2,_ => exact op2
  | 3,_ => exact op3
  | 4,_ => exact op4
  | 5,_ => exact op5
  | 6,_ => exact op6
  | 7,_ => exact op7
  | 8,_ => exact op8
  | 9,_ => exact op9
  | 10,_ => exact op10
  | 11,_ => exact op11
  | 12,_ => exact op12
  | 13,_ => exact op13
  | 14,_ => exact op14
  | 15,_ => exact op15
  | _+16,_ => omega

theorem control : ∀b c,works controlled b c b (b ^^ c) := by decide +kernel

theorem output (g : Op) (b c : Bool) :
    Act.eval 9 (first g b) (second g b c)=eval g b c :=
  (by decide +kernel : ∀q u v,Act.eval 9 (first q u) (second q u v)=eval q u v) g b c

end Rule30.LampStop.Quint.Wake.Meet
