import Rule30.RecurrentLoad

/-!
Trace a write through this shift register. The ordinary orbit uses
no interventions. In a comparison row we change one cell, either C
before the gate or the output of the gate one tick later.
-/
namespace Rule30.Recurrent
open Rule30.Packet Plan.Packed Routing Routing.Op Stride

def phaseBit (c : Bool) : Phase := if c then 2 else 6

theorem phaseBit_values (c : Bool) : values (phaseBit c) = (true,false,c) := by
  decide +revert +kernel

def toggle (x : Row) (j : Int) : Row := fun i => if i = j then !(x i) else x i

/-- Both comparison rows are at tick four. Each is obtained with one
single-cell intervention at the indicated tick. -/
def probe (operand : Bool) (x : Row) : Row :=
  if operand then step (toggle (run x 3) 73) else toggle (run x 4) 72

theorem toggle_one (x : Row) (j i : Int) :
    toggle x j i ≠ x i ↔ i = j := by
  unfold toggle
  split <;> simp_all

theorem edit_output (x : Row) : probe false x 72 = !(gate x 0) := by
  simp [probe,toggle,gate,site,time]

theorem edit_operand {x : Row} {c : Bool} (h : Ready x (phaseBit c)) :
    probe true x 72 = !(gate x 0) := by
  have e := h.read
  rw [phaseBit_values,read,Prod.mk.injEq,Prod.mk.injEq] at e
  change localRule (toggle (run x 3) 73 71) (toggle (run x 3) 73 72)
      (toggle (run x 3) 73 73) =
    !(localRule (run x 3 71) (run x 3 72) (run x 3 73))
  obtain ⟨u,v,w⟩ := e
  change run x 3 72 = false at v
  change run x 3 73 = c at w
  simp [toggle,u,v,w,localRule]

theorem changed {n a : Nat} {i : Int} {x : Row}
    (e : Has x i n a) (k : Nat) :
    Has (toggle x (i+k)) i n (a ^^^ (1 <<< k)) := by
  intro j hj
  rw [Nat.testBit_xor,e j hj,Nat.one_shiftLeft,Nat.testBit_two_pow,toggle]
  by_cases q : j = k
  · subst j; simp
  · simp [q,Ne.symm q,show i+j ≠ i+k by omega]

def edited (a j : Nat) (operand : Bool) : Nat :=
  if operand then evolve (evolve a 3 ^^^ (1 <<< (j+2))) 1
  else evolve a 4 ^^^ (1 <<< j)

theorem partial_row {x : Row} {a j n m : Nat} {i : Int} (operand : Bool)
    (h : Has x i n a) (room : m+8 ≤ n) (atGate : i+4+j = 72) :
    Has (probe operand x) (i+4) m (edited a j operand) := by
  cases operand with
  | false =>
    have out := changed (h.after (m:=m) 4 (by omega)) j
    rw [show i+↑(4:Nat)+j = 72 by omega] at out
    exact out
  | true =>
    have pre := changed (h.after (m:=m+2) 3 (by omega)) (j+2)
    rw [show i+↑(3:Nat)+↑(j+2)=73 by omega] at pre
    have out := pre.after (m:=m) 1 (by omega)
    rw [show i+↑(3:Nat)+↑(1:Nat)=i+4 by omega] at out
    exact out

private theorem seen {x : Row} {a : Nat} (h : Has x 4 94 a) :
    run x 12 67 = (evolve a 12).testBit 51 ∧
    run x 25 60 = (evolve a 25).testBit 31 ∧
    run x 38 53 = (evolve a 38).testBit 11 ∧
    run x 39 54 = (evolve a 39).testBit 11 :=
  ⟨(h.after (m:=52) 12 (by decide) 51 (by decide)).symm,
   (h.after (m:=32) 25 (by decide) 31 (by decide)).symm,
   (h.after (m:=12) 38 (by decide) 11 (by decide)).symm,
   (h.after (m:=12) 39 (by decide) 11 (by decide)).symm⟩

private def test (a b : Nat) :=
  (evolve a 12).testBit 51 ≠ (evolve b 12).testBit 51 ∧
  (evolve a 25).testBit 31 ≠ (evolve b 25).testBit 31 ∧
  (evolve a 38).testBit 11 ≠ (evolve b 38).testBit 11 ∧
  (evolve a 39).testBit 11 ≠ (evolve b 39).testBit 11

private theorem altered (c operand : Bool) :
    test (edited (word (phaseBit c)) 68 operand) (evolve (word (phaseBit c)) 4) := by
  unfold test
  decide +revert +kernel

/-- Each of the next three samples differs in the specified slot
(C, B, A successively), and the third gate output differs as well.
Other sites can differ too. -/
theorem causal {x : Row} {c : Bool} (h : Ready x (phaseBit c)) (operand : Bool) :
    run (probe operand x) 12 67 ≠ run x 16 67 ∧
    run (probe operand x) 25 60 ≠ run x 29 60 ∧
    run (probe operand x) 38 53 ≠ run x 42 53 ∧
    run (probe operand x) 39 54 ≠ run x 43 54 := by
  obtain ⟨a,b,d,e⟩ := seen (partial_row (j:=68) operand h.data (by decide) (by decide))
  obtain ⟨f,g,i,j⟩ := seen (h.data.after 4 (m:=94) (by decide))
  rw [a,b,d,e,show (16:Nat)=4+12 by decide,show (29:Nat)=4+25 by decide,
    show (42:Nat)=4+38 by decide,show (43:Nat)=4+39 by decide,
    run_add,run_add x 4 25,run_add x 4 38,run_add x 4 39,f,g,i,j]
  exact altered c operand

end Rule30.Recurrent
