import Rule30.LampStopQuintWireRead
import Rule30.LampStopQuintMergeCode
import Rule30.LampStopQuintMergeRun

/-!
Close the generated instruction back into the original one-cell
branch. All sixteen Boolean tables compile with the same duration.
Only the wiring into the binary command depends on the operand.
The fixed program following the 102-tick gate uses the table alone.
-/
namespace Rule30.LampStop.Quint.Wire
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 2000000

abbrev Table := Bool → Bool → Bool

structure Job where
  table : Table
  operand : Bool

def Job.result (a : Job) (b : Bool) := a.table b a.operand

/-- At the diagnostic output the operand is the incoming bit XOR the
actual command. Replacing the latter leaves the first argument intact. -/
def response (g : Table) (b d : Bool) := g b (b ^^ d)

def gate (g : Table) : State → State := pick
  (branch (g true false))
  (branch (g false false))
  (branch false)
  (branch (g false true))
  (branch (g true true))

theorem recover (g : Table) (b d : Bool) :
    gate g (account b d)=branch (response g b d) := by
  cases b <;> cases d <;> rfl

def latch (j : Int) (g : Table) (y : Row) :=
  Merge.supply y j (Merge.code (gate g))

def install (j : Int) (a : Job) (y : Row) :=
  enter j a.operand (latch (j-40) a.table y)

variable {x y : Row} {j : Int} {b d : Bool} {g : Table} {a : Job}

theorem feed (h : Fits x j (face j (account b d) (latch j g y))) :
    Fits (run x 420) (j-168) (face (j-168) (branch (response g b d)) y) := by
  have z : Fits x j (Merge.load y j (Merge.code (gate g) ++ []) (account b d)) := by
    rw [List.append_nil];exact h
  have e := Merge.travel z
  rw [Merge.correct,recover,Merge.length,
    show j-12*↑(14:Nat)=j-168 by omega,Merge.load,Merge.supply] at e
  exact e

theorem input (h : Fits x j (face j (branch b) y)) : x (j-4)=b := by
  rw [h _ (by omega),face,if_neg (by omega),if_pos (by omega),
    show (j-4-(j-13)).toNat=9 by omega]
  cases b <;> rfl

def edited (x : Row) (j : Int) (d : Bool) := put (run x 42) (j-30) d

theorem operate (h : Fits x j (face j (branch b) (install j a y))) :
    run x 42 (j-30)=(b ^^ a.operand) ∧
    Fits (run x 522) (j-208) (face (j-208) (branch (a.result b)) y) ∧
    ∀d,Fits (run (edited x j d) 480) (j-208)
      (face (j-208) (branch (response a.table b d)) y) := by
  rw [install] at h
  obtain ⟨r,q,v⟩ := execute h
  have e : response a.table b (b ^^ a.operand)=a.result b := by
    unfold response Job.result
    cases b <;> simp
  rw [show 522=102+420 by decide,run_add,show 480=60+420 by decide,
    ←show j-40-168=j-208 by omega,←e]
  refine ⟨r,feed q,fun d => ?_⟩
  rw [run_add]
  exact feed (v d)

theorem reads (h : Fits x j (face j (branch b) (install j a y))) (d : Bool) :
    x (j-4)=b ∧ run x 42 (j-30)=(b ^^ a.operand) ∧
    run x 522 (j-212)=a.result b ∧ run (edited x j d) 480 (j-212)=response a.table b d := by
  have z := operate h
  rw [←show j-208-4=j-212 by omega]
  exact ⟨input h,z.1,input z.2.1,input (z.2.2 d)⟩

theorem sensitive (h : Fits x j (face j (branch b) (install j a y))) :
    run (edited x j (!(b ^^ a.operand))) 480 (j-212) ≠ run x 522 (j-212) ↔
      a.table b false ≠ a.table b true := by
  have r := reads h (!(b ^^ a.operand))
  rw [r.2.2.1,r.2.2.2,response,Job.result]
  cases b <;> cases a.operand <;> first | rfl | exact ne_comm

end Rule30.LampStop.Quint.Wire
