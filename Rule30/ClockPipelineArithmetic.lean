import Rule30.ClockPipelineResult
import Rule30.GridDelayStore

/-!
A generated zero-test bit controls the sign of the next group of
updates. Each instruction has two fresh lists of operands. The
resulting nonnegative value is compared with zero before the
following instruction. Only the flag is retained.
-/
namespace Rule30.ClockPipeline
open ForwardLoom
open Grid.DelayWord (Edit amount bias modified)

structure Instruction where
  fixed : List Edit
  selected : List Edit

namespace Instruction

def value (c : Instruction) (flag : Bool) : Int :=
  amount c.fixed + if flag then -amount c.selected else amount c.selected

def flag (c : Instruction) (s : Bool) := decide (c.value s=0)

def stage (c : Instruction) : Stage :=
  ⟨Grid.DelayWord.modify c.selected,Grid.DelayWord.modify c.fixed,
    bias c.selected+bias c.fixed⟩

theorem charge (c : Instruction) (s : Bool) :
    (c.stage.total s:Int)-↑c.stage.bound=c.value s := by
  have fixedPart := (modified c.fixed).2.1
  have pos := (modified c.selected).2.1
  have neg := Weave.reflected (Grid.DelayWord.modify c.selected) false
  rw [(modified c.selected).2.2.1] at neg
  change Weave.score (Grid.DelayWord.modify c.selected) false+
    Weave.score (Grid.DelayWord.modify c.selected) true=_ at neg
  unfold stage Stage.total value
  cases s <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

theorem allowed (c : Instruction) (s : Bool) :
    c.stage.Valid s ↔ 0≤c.value s := by
  rw [←c.charge]
  unfold Stage.Valid;omega

theorem controls (c : Instruction) (s : Bool) : c.stage.answer s=c.flag s := by
  apply Bool.eq_iff_iff.mpr
  simp only [Stage.answer,flag,decide_eq_true_eq]
  rw [←c.charge]
  omega

end Instruction

def legal : List Instruction → Bool → Prop
  | [], _ => True
  | c::cs, s => 0≤c.value s ∧ legal cs (c.flag s)

def result : List Instruction → Bool → Bool
  | [], s => s
  | c::cs, s => result cs (c.flag s)

def compile (cs : List Instruction) := cs.map Instruction.stage
def machine (cs : List Instruction) (b : Bool) := seed (compile cs) b

theorem compiled (cs : List Instruction) (s : Bool) :
    (Valid (compile cs) s ↔ legal cs s) ∧ output (compile cs) s=result cs s := by
  induction cs generalizing s with
  | nil => exact ⟨Iff.rfl,rfl⟩
  | cons c cs ih =>
    rw [show compile (c::cs)=c.stage::compile cs by rfl,Valid,legal,output,result,
        c.allowed,c.controls,(ih _).1,(ih _).2]
    exact ⟨Iff.rfl,rfl⟩

/-- At each split the actual operand of the next instruction equals
the zero flag of the prefix. This is on the same row as the alarm. -/
theorem sample (xs ys : List Instruction) (s : Bool) (h : legal (xs++ys) s) :
    run (machine (xs++ys) s) (duration (compile xs)) (site (compile xs) (compile ys)) =
      result xs s := by
  have v := (compiled _ s).1.mpr h
  have e : compile (xs++ys)=compile xs++compile ys := List.map_append
  rw [e] at v
  rw [machine,e,live v,(compiled xs s).2]

theorem physical (cs : List Instruction) (s : Bool) (h : legal cs s) :
    ClockAlarm.Rings (machine cs s) ↔ result cs s=false := by
  rw [machine,alarm ((compiled _ _).1.mpr h),(compiled cs s).2]

end Rule30.ClockPipeline
