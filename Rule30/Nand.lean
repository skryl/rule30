import Rule30.Register

/-! Compose physical NAND instructions without replacing cells after
initialization. Four left-moving sites per four ticks then transport
the result on the same period-28 carrier. -/
namespace Rule30.Nand
open Carrier Commands Register

def nand (a b : Bool) := !(a && b)

def load (c : Bool) := pulses (if c then "00012" else "00222")

theorem load_spec (c v : Bool) : applyOps (word false v) (load c) = word c v := by
  decide +revert +kernel

theorem nand_spec (u v : Bool) :
    applyOps (word u v) (instruction 7) = word false (nand u v) := by
  rw [table]
  cases u <;> cases v <;> decide

def more (w : List Bool) := w.flatMap fun c => load c ++ instruction 7

def source (w : List Bool) := (instruction 7 ++ more w) ++ pulses "0"

def encoding := encoder source

def value (a b : Bool) (w : List Bool) := w.foldl nand (nand a b)

def ticks (w : List Bool) := 7 + 12*w.length

theorem length_more (w : List Bool) : (more w).length = 12*w.length := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have e (a : Bool) : (load a ++ instruction 7).length = 12 := by decide +revert
    unfold more at *
    rw [List.flatMap_cons, List.length_append, e, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem length_first (w : List Bool) : (instruction 7 ++ more w).length = ticks w := by
  rw [List.length_append, length_more]
  rfl

theorem length_source (w : List Bool) : (source w).length = ticks w+1 := by
  rw [source, List.length_append, length_first]
  rfl

theorem apply_append (r : Nat) (q s : List Op) :
    applyOps r (q++s) = applyOps (applyOps r q) s := List.foldl_append

theorem more_spec (w : List Bool) (b : Bool) :
    applyOps (word false b) (more w) = word false (w.foldl nand b) := by
  induction w generalizing b with
  | nil => rfl
  | cons c w ih =>
    change applyOps _ ((load c ++ instruction 7) ++ more w) = _
    rw [apply_append, apply_append, load_spec, nand_spec, show nand c b = nand b c by
      simp [nand, Bool.and_comm], ih]
    rfl

theorem computed (a b : Bool) (w : List Bool) :
    applyOps (word a b) (instruction 7 ++ more w) = word false (value a b w) := by
  rw [apply_append, nand_spec, more_spec]
  rfl

variable (a b : Bool)

/-- Checkpoint after the first gate and any number of further operands.
The next gate can use the same physical register. -/
theorem checkpoint (u v : List Bool) :
    let x := encoding.row (a::b::(u++v))
    Ready (ray x (ticks u)) (more v ++ pulses "0") (ticks u) (word false (value a b u)) := by
  have h := initial source (u++v) a b
  have eq : source (u++v) = (instruction 7 ++ more u) ++ (more v ++ pulses "0") := by
    simp [source, more, List.flatMap_append, List.append_assoc]
  rw [eq] at h
  have r := h.run
  rw [computed, length_first, Nat.zero_add] at r
  exact r

theorem read (u v : List Bool) :
    run (encoding.row (a::b::(u++v))) (ticks u) (8-↑(ticks u)) = value a b u :=
  (checkpoint a b u v).data.result

private theorem finish (u v : Bool) (w : List Bool) :
    applyOps (word u v) (source w) = 63 + (if value u v w then 128 else 0) := by
  rw [source, apply_append, computed]
  cases value u v w <;> decide

private theorem background_at (n : Nat) : ray background (4*n) = background := by
  induction n with
  | zero => funext i; simp [ray, run]
  | succ n ih => rw [Nat.mul_succ, add, ih, cycle]

/-- One final pulse restores the carrier through site 7 while preserving
the computed bit at 8. -/
theorem handoff (w : List Bool) :
    Gate (ray (encoding.row (a::b::w)) (ticks w+1)) true (value a b w) := by
  have h : Ready (encoding.row (a::b::w)) (source w ++ []) 0 (word a b) := by
    rw [List.append_nil]
    exact initial source w a b
  have r := h.run
  rw [finish, length_source, Nat.zero_add] at r
  have l := r.left
  rw [program, show ticks w+1 = 4*(2+3*w.length) by unfold ticks; omega, background_at] at l
  intro j hj
  by_cases lo : j ≤ 0
  · rw [show ticks w+1 = 4*(2+3*w.length) by unfold ticks; omega, l _ lo]
    simp [input, show j ≠ 1 by omega, show j ≠ 8 by omega]
  have sample (v : Bool) (k : Fin 8) :
      (63 + (if v then 128 else 0) : Nat).testBit k.val = input true v (k.val+1) := by
    decide +revert +kernel
  have hit := (r.data (j-1).toNat (by omega)).trans (sample (value a b w) ⟨(j-1).toNat, by omega⟩)
  change ray _ _ (↑(j-1).toNat+1) = input true (value a b w) (↑(j-1).toNat+1) at hit
  rwa [show (↑(j-1).toNat:Int)+1 = j by omega] at hit

/-- A single autonomous orbit, two independent initial operands and an
arbitrary sequence of further operands. -/
theorem output (w : List Bool) (k : Nat) :
    run (encoding.row (a::b::w)) (ticks w+1+4*k) (8-↑(ticks w+1+4*k : Nat)) = value a b w := by
  have e := (handoff a b w).buffer k
  rwa [← add] at e

end Rule30.Nand
