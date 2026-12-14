import Rule30.Quad.CommandMachine

/-!
Exact 272-bit constants for replay by packed row updates. For each
opcode, a single zero input determines the first 272 controller bits.
A difference in those bits would survive on the rightmost differing
ray and contradict the checked output word at tick 272.
-/
namespace Rule30.Quad.Command
open Packet (Has evolve)
open Plan.Packed (join)
open Compact (Suffix)

def block (op : Op) : Nat := match op with
  | .clear => 0xa1ff546e5c42ad83abb54033fa56e221af0323b6954a52e49cc0e73627d695222f2
  | .erase => 0x1d53b8c6e5c42ad83abb54033fa56e221af0323b6954a52e49cc0e73627d695222f2
  | .both => 0x837e874bea9c6d83abb54033fa56e221af0323b6954a52e49cc0e73627d695222f2
  | .keep => 0xd9b49e2ae5c42ad83abb54033fa56e221af0323b6954a52e49cc0e73627d695222f2
  | .invert => 0x2837e874bea9c6d83abb54033fa56e221af0323b6954a52e49cc0e73627d695222f2
  | .nand => 0x39b49e2ae5c42ad83abb54033fa56e221af0323b6954a52e49cc0e73627d695222f2
  | .imply => 0x5ecf6346e5c42ad83abb54033fa56e221af0323b6954a52e49cc0e73627d695222f2
  | .set => 0x6d53b8c6e5c42ad83abb54033fa56e221af0323b6954a52e49cc0e73627d695222f2

def fast (op : Op) (a : Nat) := evolve (join 1 272 (block op) a) 272

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem calibrate (op : Op) : evolve (block op) 272=cycle op 0 ∧ block op<2^272 :=
  by cases op <;> decide +kernel

variable {x y : Row} {a : Nat} {p : Bool} {op : Op} {v : Motion.Tape}

theorem suffix_equal (s : Suffix (run x 272) 1 a) (t : Suffix (run y 272) 1 a)
    (e : ∀ j>0, x j=y j) (j : Int) (lo : -271≤j) : x j=y j := by
  by_cases eq : x=y
  · rw [eq]
  obtain ⟨i,h⟩ := exists_rightmost eq e
  by_cases hi : i<j
  · exact h.2 _ hi
  have z := (h.after 272).1
  rw [show i+↑(272:Nat)=1+↑(i+271).toNat by omega,←s,←t] at z
  contradiction

set_option exponentiation.threshold 300 in
theorem fixedBlock (op : Op) (v : Motion.Tape) (i : Nat) (lt : i<272) :
    (block op).testBit i=controller op v (271-i) := by
  let z : Row := fun j => if j≤0 then controller op v (-j).toNat else false
  let u : Row := fun j => (block op).testBit (j+271).toNat
  have l : Input z (controller op v) true := by
    apply make
    · intro k
      simp [z,show 0-↑k≤(0:Int) by omega]
    · rfl
    intro j lo hi
    simp [z,show ¬j≤0 by omega]
  have t : Suffix z 1 0 := by intro k;simp [z,show ¬(1:Int)+↑k≤0 by omega]
  have s : Suffix u (-271) (block op) := by
    intro k
    rw [show u (-271+↑k)=(block op).testBit (-271+↑k+271:Int).toNat by rfl,
      show (-271+↑k+271:Int).toNat=k by omega]
  have w := s.after 272
  rw [(calibrate op).1] at w
  have e : ∀ j>0, u j=z j := by
    intro j hj
    rw [show u j=(block op).testBit (j+271).toNat by rfl,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (calibrate op).2
        (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [z,show ¬j≤0 by omega]
  have a := suffix_equal w (l.cycle t) e (-271+↑i) (by omega)
  rw [←s] at a
  simpa only [z,if_pos (show (-271:Int)+↑i≤0 by omega),
    show (-(-271+↑i):Int).toNat=271-i by omega] using a

theorem Input.block (h : Input x (controller op v) p) :
    Has x (-271) 272 (Command.block op) := by
  intro i hi
  rw [fixedBlock op v _ hi,show (-271:Int)+↑i=0-↑(271-i) by omega,h.left]

theorem Input.fast (h : Input x (controller op v) p) (s : Suffix x 1 a) :
    Suffix (run x 272) 1 (Command.fast op a) := by
  have z := Suffix.prepend (j:=(-271)) (n:=272) s h.block
  exact z.after 272

theorem Input.formula (h : Input x (controller op v) p) (s : Suffix x 1 a) :
    Command.cycle op a=Command.fast op a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [(h.fast s) i,(h.cycle s) i]

end Rule30.Quad.Command
