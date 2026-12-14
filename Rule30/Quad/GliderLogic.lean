import Rule30.Quad.GliderPath

/-!
The two records meet at the seam between offsets 2 and 3 of a
13-ray window. At the cut the command has written p XOR q at
offset 10. Its negated copy selects the NAND at 6. A copy of
that result at 4 controls the update at 2, in the target record.

Two separate interventions below test these causal connections.
Neither is used to prepare the machine or propagate its state.
-/
namespace Rule30.Quad.Glider.Transfer
open Packet Plan.Packed Ruler

def window (q p d : Bool) := snapshot q p d >>> (size d-3)

def output (q p d : Bool) := d ^^ (q && !p)

def choose (q v d : Bool) := (!(d ^^ q)) ^^ v

def set (x : Row) (j : Int) (v : Bool) : Row := fun k => if k=j then v else x k

private def replaceBit (n a i : Nat) (v : Bool) :=
  pack (fun k => if k=i then v else a.testBit k) n

variable {q p d : Bool} {j : Int} {x : Row} {n a : Nat}

private theorem edited (h : Has x j n a) (i : Nat) (v : Bool) :
    Has (set x (j+i) v) j n (replaceBit n a i v) := by
  intro k hk
  simp only [replaceBit,pack_bit,hk,decide_true,Bool.true_and,Bool.and_true,set,h k hk]
  by_cases e : k=i
  · simp [e]
  simp [e,show j+↑k≠j+↑i by omega]

theorem cut (h : Has x j (size d+10) (snapshot q p d)) :
    Has x (j+size d-3) 13 (window q p d) := by
  have enough : 3≤size d := by cases d <;> decide
  intro i hi
  rw [window,Nat.testBit_shiftRight,h _ (by omega)]
  congr 1;omega

structure Logic (x : Row) (j : Int) (q p d : Bool) : Prop where
  written : x (j+10)=(p ^^ q)
  inverted : frame x 1 (j+8)=(!(p ^^ q))
  high : frame x 1 (j+6)=q
  low : frame x 1 (j+7)=(!q)
  decision : frame x 2 (j+6)=(!(p && q))
  operand : frame x 4 (j+2)=(!(d ^^ q))
  gap : frame x 4 (j+3)=false
  arrived : frame x 4 (j+4)=(!(p && q))
  target : frame x 5 (j+2)=output q p d
  reader : frame x 5 (j+1)=d
  bias : frame x 5 j=true
  used : frame x 6 j=(!(d || output q p d))

private theorem logicCheck (q p d : Bool) :
    let a := window q p d
    a.testBit 10=(p ^^ q) ∧
    (evolve a 1).testBit 8=(!(p ^^ q)) ∧
    (evolve a 1).testBit 6=q ∧ (evolve a 1).testBit 7=(!q) ∧
    (evolve a 2).testBit 6=(!(p && q)) ∧
    (evolve a 4).testBit 2=(!(d ^^ q)) ∧ (evolve a 4).testBit 3=false ∧
    (evolve a 4).testBit 4=(!(p && q)) ∧
    (evolve a 5).testBit 2=output q p d ∧ (evolve a 5).testBit 1=d ∧
    (evolve a 5).testBit 0=true ∧ (evolve a 6).testBit 0=(!(d || output q p d)) := by
  decide +revert +kernel

theorem logic (h : Has x j 13 (window q p d)) : Logic x j q p d := by
  obtain ⟨a,b,c,e,f,g,k,l,m,s,t,w⟩ := logicCheck q p d
  have u := after h 1 (m:=11) (by decide)
  have v := after h 4 (m:=5) (by decide)
  have r := after h 5 (m:=3) (by decide)
  have y := r 0 (by decide)
  have z := after h 6 (m:=1) (by decide) 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at y z
  exact ⟨(h 10 (by decide)).symm.trans a,(u 8 (by decide)).symm.trans b,
    (u 6 (by decide)).symm.trans c,(u 7 (by decide)).symm.trans e,
    (after h 2 (m:=9) (by decide) 6 (by decide)).symm.trans f,
    (v 2 (by decide)).symm.trans g,(v 3 (by decide)).symm.trans k,
    (v 4 (by decide)).symm.trans l,(r 2 (by decide)).symm.trans m,
    (r 1 (by decide)).symm.trans s,y.symm.trans t,z.symm.trans w⟩

private theorem checkCommand (q p d z : Bool) :
    let a := replaceBit 13 (window q p d) 10 z
    (evolve a 2).testBit 6=(!(q && !z)) ∧
    (evolve a 4).testBit 2=(!(d ^^ q)) ∧
    (evolve a 5).testBit 2=(d ^^ (q && z)) := by
  decide +revert +kernel

/-- Diagnostic. Replacing the command bit alone controls the decision
and the target write on the enabled orbit. -/
theorem substituteCommand (h : Has x j 13 (window q p d)) (z : Bool) :
    let y := set x (j+10) z
    frame y 2 (j+6)=(!(q && !z)) ∧ frame y 4 (j+2)=(!(d ^^ q)) ∧
    frame y 5 (j+2)=(d ^^ (q && z)) := by
  obtain ⟨a,b,c⟩ := checkCommand q p d z
  have e := edited h 10 z
  exact ⟨(after e 2 (m:=9) (by decide) 6 (by decide)).symm.trans a,
    (after e 4 (m:=5) (by decide) 2 (by decide)).symm.trans b,
    (after e 5 (m:=3) (by decide) 2 (by decide)).symm.trans c⟩

private theorem checkDecision (q p d v : Bool) :
    let a := replaceBit 9 (evolve (window q p d) 2) 6 v
    (evolve a 2).testBit 2=(!(d ^^ q)) ∧ (evolve a 2).testBit 3=false ∧
    (evolve a 2).testBit 4=v ∧ (evolve a 3).testBit 2=choose q v d ∧
    (evolve a 4).testBit 0=(!(d || choose q v d)) := by
  decide +revert +kernel

/-- Diagnostic. Supplying either decision leaves the operand unchanged
and selects opposite writes, even if the launch inputs are disabled. -/
theorem substituteDecision (h : Has x j 13 (window q p d)) (v : Bool) :
    let y := set (frame x 2) (j+6) v
    frame y 2 (j+2)=(!(d ^^ q)) ∧ frame y 2 (j+3)=false ∧ frame y 2 (j+4)=v ∧
    frame y 3 (j+2)=choose q v d ∧ frame y 4 j=(!(d || choose q v d)) := by
  obtain ⟨a,b,c,f,g⟩ := checkDecision q p d v
  have e := edited (after h 2 (m:=9) (by decide)) 6 v
  have u := after e 2 (m:=5) (by decide)
  have w := after e 4 (m:=1) (by decide) 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at w
  exact ⟨(u 2 (by decide)).symm.trans a,(u 3 (by decide)).symm.trans b,
    (u 4 (by decide)).symm.trans c,(after e 3 (m:=3) (by decide) 2 (by decide)).symm.trans f,
    w.symm.trans g⟩

/-- The control wire and the target wire are read by the very next
local Rule 30 update. -/
theorem useTarget (r : Logic x j q p d) (w : Bool) :
    frame (set (frame x 5) (j+2) w) 1 j=(!(d || w)) := by
  rw [frame,show 1=0+1 by decide,run,step,run,show j+↑(0+1:Nat)-1=j by omega,
    show j+↑(0+1:Nat)+1=j+2 by omega,show j+↑(0+1:Nat)=j+1 by omega]
  simp [set,show j≠j+2 by omega,show j+1≠j+2 by omega,r.bias,r.reader,localRule]

end Rule30.Quad.Glider.Transfer
