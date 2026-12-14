import Rule30.TappedSwitch

/-!
Two phases on a single orbit. A high bit written by one register
selects a different permanently repeating instruction for the next
pair of registers. Their four physical input sites agree.
-/
namespace Rule30.Ruler.Tapped.Six.Route
open CoupledCPU CoupledCPU.Interleave

def data : Nat → Nat
  | 0 => 0xfbf2ddd115
  | 1 => 0xfbf2ddd007
  | 2 => 0xfbf2ddd129
  | 3 => 0xfbf2ddd025
  | 4 => 0xfbf2ddd112
  | 5 => 0xfbf2ddd000
  | 6 => 0xfbf2ddd12c
  | 7 => 0xfbf2ddd020
  | 8 => 0xfbf2ddd117
  | 9 => 0xfbf2ddd005
  | 10 => 0xfbf2ddd12a
  | 11 => 0xfbf2ddd026
  | 12 => 0xfbf2ddd110
  | 13 => 0xfbf2ddd002
  | 14 => 0xfbf2ddd12f
  | 15 => 0xfbf2ddd023
  | 16 => 0xfbf2ddd515
  | 17 => 0xfbf2ddd441
  | 18 => 0xfbf2ddd521
  | 19 => 0xfbf2ddd475
  | 20 => 0xfbf2ddd510
  | 21 => 0xfbf2ddd446
  | 22 => 0xfbf2ddd526
  | 23 => 0xfbf2ddd472
  | 24 => 0xfbf2ddd516
  | 25 => 0xfbf2ddd442
  | 26 => 0xfbf2ddd523
  | 27 => 0xfbf2ddd476
  | 28 => 0xfbf2ddd513
  | 29 => 0xfbf2ddd445
  | 30 => 0xfbf2ddd524
  | 31 => 0xfbf2ddd471
  | _ => 0

def expected (i : Nat) := data (advance i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table :
    Batch.evaluate 32 (Batch.ribbon 32 data) 2048 = Batch.ribbon 32 expected := by
  decide +kernel

def instr (b : Bool) : Op := if b then 0x02e else 0x76d

private theorem next_slot (b : Bool) (n : Nat) :
    slot b (n+1)=advance (slot b n) := by
  unfold slot advance
  cases b <;> simp [Bool.toNat] <;> split <;> omega

private theorem arithmetic (b : Bool) (n : Nat) :
    upperBits (data (slot b (n+1))) =
      Interleave.next (instr b) (upperBits (data (slot b n))) := by
  rw [next_slot]
  have p : ∀ (b : Bool) (j : Fin 16),
      upperBits (data (advance (16*b.toNat+j.val))) =
      Interleave.next (instr b) (upperBits (data (16*b.toNat+j.val))) := by
    decide +kernel
  exact p b ⟨n%16,by omega⟩

def Ready (x : Row) (b : Bool) := Strip x (data (slot b 0))
variable {x : Row} {b : Bool}

theorem Ready.invert (h : Ready x b) :
    Ready (Channel.flipAt x (-10)) (!b) := by
  cases b <;> exact Strip.flip h 10 (by decide)

theorem Ready.source (h : Ready x b) : x (-10)=b := by
  have p := Strip.body h 10 (by decide)
  cases b <;> exact p.symm

theorem Ready.initial (h : Ready x b) :
    upper x = pair 3 0 ∧ x (-20)=true := by
  have a := Strip.upper h
  have r := Strip.body h 0 (by decide)
  cases b <;> exact ⟨a,r.symm⟩

theorem Ready.steps (h : Ready x b) (n : Nat) :
    Strip (frame x (24576*n)) (data (slot b n)) := by
  induction n with
  | zero => rw [Nat.mul_zero,origin];exact h
  | succ n ih =>
    have v := table
    rw [Batch.evaluate_eq] at v
    have small : slot b n < 32 := by unfold slot;cases b <;> simp [Bool.toNat] <;> omega
    rw [Nat.mul_succ,add,next_slot]
    exact Batch.sound (n:=2048) (L:=32) (j:=slot b n) (f:=data) (g:=expected) small ih v

theorem Ready.returns (h : Ready x b) (n : Nat) :
    Ready (frame x (24576*(16*n))) b := by
  have a := h.steps (16*n)
  rw [slot,show 16*n%16=0 by omega] at a
  exact a

theorem Ready.exec (h : Ready x b) (n : Nat) :
    upper (frame x (24576*n)) = pace (instr b) (pair 3 0) n := by
  rw [(h.steps n).upper]
  induction n with
  | zero => cases b <;> decide +kernel
  | succ n ih => rw [arithmetic,pace_succ,ih]

theorem Ready.both (h : Ready x b) (n : Nat) :
    upper (frame x (24576*n)) = pace (instr (x (-10))) (pair 3 0) n ∧
    upper (frame (Channel.flipAt x (-10)) (24576*n)) =
      pace (instr (!x (-10))) (pair 3 0) n := by
  rw [h.source]
  exact ⟨h.exec n,h.invert.exec n⟩

end Rule30.Ruler.Tapped.Six.Route
