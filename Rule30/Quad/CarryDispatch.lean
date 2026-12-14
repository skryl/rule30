import Rule30.Quad.CarryProof

/-!
With a true carrier, controls p and q modify two sites one tick
apart. The final read is (not q) AND ((not p) OR the ordinary read).
This law is uniform over the entire right exterior.
-/
namespace Rule30.Quad.Carry
open Compact (processor AtRead alarm)
open Station (Ready)
open Fresh (assign)
open Parity.Choice (toggle)

variable {x : Row} {b : Bool}

theorem unchanged (x : Row) (j : Int) : assign x j (x j)=x := by
  funext i
  by_cases e : i=j <;> simp [assign,e]

theorem reading (h : Ready x processor b) : AtRead (run x 35) := by
  have w := h.left
  rw [←Station.fixed] at w
  exact (Probe.ready w h.data).1

def hold (x : Row) (p : Bool) := run (assign (run x 3) 3 p) 1
def submit (x : Row) (p q : Bool) := run (assign (hold x p) 1 q) 31
def gate (p q answer : Bool) := !q && (!p || answer)

theorem standard (x : Row) : submit x (run x 3 3) (run x 4 1)=run x 35 := by
  rw [submit,hold,unchanged,←run_add,show 3+1=4 by decide,unchanged,←run_add]

theorem untied (x : Row) (p : Bool) : hold x p 1=run x 4 1 := by
  rw [hold,show 4=3+1 by decide,run_add]
  have e (y : Row) : run y 1 1=localRule (y 0) (y 1) (y 2) := by rfl
  rw [e,e]
  simp [assign]

private theorem high (h : Ready x processor true) :
    hold x true=run x 4 := by
  have e := (cells h).1
  rw [hold,←e,unchanged,←run_add]

private theorem low (h : Ready x processor true) :
    hold x false=altered x := by
  rw [hold,altered,toggle,(cells h).1]
  rfl

private theorem variants (x : Row) (a : Bool) (lo : x 1=false)
    (e : AtRead (run x 31) ∧ run x 31 1=a)
    (f : AtRead (run (toggle x 1) 31) ∧ run (toggle x 1) 31 1=false) (q : Bool) :
    AtRead (run (assign x 1 q) 31) ∧ run (assign x 1 q) 31 1=(!q && a) := by
  cases q
  · rw [←lo,unchanged]
    simpa [lo] using e
  rw [toggle,lo] at f
  exact f

theorem computation (h : Ready x processor true) (p q : Bool) :
    AtRead (submit x p q) ∧ submit x p q 1=gate p q (run x 35 1) := by
  rw [submit,gate]
  cases p
  · rw [low h]
    have v := hot h
    exact variants (altered x) true v.1 v.2.1 v.2.2 q
  rw [high h]
  have z : AtRead (run (run x 4) 31) ∧ run (run x 4) 31 1=run x 35 1 := by
    rw [←run_add,show 4+31=35 by decide]
    exact ⟨reading h,rfl⟩
  have e : run x 4 1=false := (cells h).2
  simp only [Bool.not_true,Bool.false_or]
  exact variants (run x 4) (run x 35 1) e z (cold h) q

theorem response (h : Ready x processor true) (p q : Bool) :
    (alarm.fires (submit x p q) ↔ gate p q (run x 35 1)=true) ∧
    Ready (run (submit x p q) 237) processor (!(gate p q (run x 35 1))) := by
  obtain ⟨atRead,e⟩ := computation h p q
  constructor
  · rw [Compact.fires,and_iff_right atRead.marker,e]
  rw [←e]
  exact Parity.Choice.finish atRead

end Rule30.Quad.Carry
