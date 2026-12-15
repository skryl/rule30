import Rule30.TwoReachPairProgram

/-!
Physical readout at program- and data-independent dates for each
fixed table size and entry label. The first eight sites of a block
contain the counter parities. The raw site-7 change in exactly one
slot marks the starting label and two high-part comparisons.
-/
namespace Rule30.Two.Reach.Pair
open Ray (State Table Label)
open Register (Reg decode state)

variable {m : Nat}

def input (p : Table m) (s : State m) : Row := Register.input (program p s) (low s)

def width (q : Label m) (j : Nat) :=
  82+18*(pins q (j/2/fields m) (j/2%fields m)).length

def count (q : Label m) : Nat → Nat
  | 0 => 0
  | j+1 => count q j+width q j

def sample (q : Label m) (x : Row) (j : Nat) : Row := fun z =>
  run x (13*count q j) (-6*(count q j:Int)+z)

def parity (q : Label m) (x : Row) (i : Nat) := decode (sample q x (base m i))

def pulse (q : Label m) (x : Row) (i k : Nat) :=
  sample q x (place m i k) 7 ^^ sample q x (place m i k+1) 7

def field (q : Label m) (x : Row) (i : Nat) :=
  ((List.range (fields m)).find? (pulse q x i)).getD 0

theorem schedule (p : Table m) (s : State m) (j : Nat) :
    Register.turns (program p s) j=count s.pc j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Register.turns,count,ih]
    simp only [program,slot,Register.Instruction.length,query_cost,width]
    omega

theorem observe (p : Table m) (s : State m) (j : Nat) :
    sample s.pc (input p s) j=Register.cell (program p s) (low s) j := by
  funext z
  rw [sample,←schedule p s j]
  rfl

theorem sites (p : Table m) (s : State m) (j : Nat) :
    let r := state (program p s) (low s) j
    sample s.pc (input p s) j 7=r.val.testBit 0 ∧ sample s.pc (input p s) j 4=r.val.testBit 1 := by
  have e := Register.physical (program p s) (low s) j
  rw [observe]
  exact ⟨e.1,e.2.1⟩

theorem carried (p : Table m) (s : State m) (i : Nat) :
    parity s.pc (input p s) i=low (atStart p s i) := by
  have a := sites p s (base m i)
  exact (Register.decoded a.1 a.2).trans (register p s i)

theorem pulse_iff (p : Table m) (s : State m) (i : Nat) {k : Nat} (h : k<fields m) :
    pulse s.pc (input p s) i k=true ↔ aim p s i=k := by
  rw [pulse,(sites p s _).1,(sites p s _).1,state,(positioned p s i h).1]
  let r := state (program p s) (low s) (place m i k)
  change (r.val.testBit 0 ^^ ((slot p s i k false).step r).val.testBit 0)=true ↔ _
  simp only [Register.Instruction.step,slot,query_iff,Bool.false_eq_true,if_false,aim,atStart]
  split <;> simp_all [(involution _).2]

theorem found (p : Table m) (s : State m) (i : Nat) :
    field s.pc (input p s) i=aim p s i := by
  unfold field
  cases h : (List.range (fields m)).find? (pulse s.pc (input p s) i) with
  | none =>
    have a : aim p s i<fields m := bounded _
    exact False.elim (List.find?_eq_none.mp h _ (List.mem_range.mpr a)
      ((pulse_iff p s i a).mpr rfl))
  | some k =>
    have a : k<fields m := List.mem_range.mp (List.mem_of_find?_eq_some h)
    exact ((pulse_iff p s i a).mp (List.find?_some h)).symm

/-- A recurrence on raw samples of one actual orbit. -/
theorem transition (p : Table m) (s : State m) (i : Nat) :
    let x := input p s
    parity s.pc x (i+1)=update p (field s.pc x i) (parity s.pc x i) := by
  dsimp only
  rw [carried,carried,found,aim,result,atStart,advance]
  rfl

end Rule30.Two.Reach.Pair
