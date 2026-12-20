import Rule30.LampStopQuintFormulaRun

/-!
An AND at the outermost level needs only one execution of each
operand. The first formula leaves a genuine one-cell branch. The
second acts on that branch and tests for a zero-state output. Both
programs are fixed in the original board before any ticks run.
-/
namespace Rule30.LampStop.Quint.Formula
open Pulse.Five (Formula)
open Two.Barrington (Cycle rank target)
open Act
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {α : Type}
variable {β : Type} {x : Row} {j : Int} {f : Formula α} {v : α → Bool}
variable {g : Formula β} {u : β → Bool} {d : Bool} {w : List Act}

def follow (g : Formula β) (u : β → Bool) :=
  (compile g .b false).map (issue u)
def duration (g : Formula β) := (compile g .b false).length

theorem second (g : Formula β) (u : β → Bool) (d : Bool) :
    decide (eval (follow g u) (branch d)=0)=(d && g.eval u) := by
  have e : branch d=relabel (if d then 3 else 4) := by cases d <;> rfl
  rw [e]
  change decide (apply u (compile g .b false) _=0)=_
  rw [correct,Bool.xor_false]
  cases d <;> cases g.eval u <;> rfl

theorem accept (h : Fits x j (board j (follow g u ++ w) (branch d))) :
    run x (30*duration g) (j-12*↑(duration g)-2)=(d && g.eval u) := by
  have y := (read h).1
  rw [second,show (follow g u).length=duration g by exact List.length_map _] at y
  exact y

def clock (f : Formula α) (g : Formula β) := 30*turns f+30*duration g
def atSite (j : Int) (f : Formula α) (g : Formula β) := j-12*↑(turns f)-12*↑(duration g)-2

theorem both (h : Fits x j (board j (program f v ++ (follow g u ++ w)) 1)) :
    run x (clock f g) (atSite j f g)=(f.eval v && g.eval u) := by
  rw [clock,run_add]
  exact accept (link h).2

theorem forced (h : Fits x j (board j (program f v ++ (follow g u ++ w)) 1)) (d : Bool) :
    run (HiddenTile.Relay.put (run x (30*turns f)) (j-12*↑(turns f)-4) d)
      (30*duration g) (atSite j f g)=(d && g.eval u) :=
  accept (change h d)

/-- The live cell affects the result if and only if the second formula is true. -/
theorem sensitive (h : Fits x j (board j (program f v ++ (follow g u ++ w)) 1)) :
    run (HiddenTile.Relay.put (run x (30*turns f)) (j-12*↑(turns f)-4) (!f.eval v))
      (30*duration g) (atSite j f g)≠run x (clock f g) (atSite j f g) ↔ g.eval u=true := by
  rw [forced h,both h]
  cases f.eval v <;> cases g.eval u <;> decide

theorem atom (h : Fits x j (board j (program f v ++ (follow g u ++ w)) 1))
    {i : α} {neg : Bool} {a : Act} {l r : Script α}
    (e : test f=l ++ (.test i neg,a) :: r) (p : a≠.hold) :
    run x (30*l.length) (j-12*↑l.length-port (if neg then .hold else a))=v i := by
  rw [program,e,List.map_append,List.map_cons,List.append_assoc,List.cons_append] at h
  have z := action h (if neg then .hold else a)
  rw [List.length_map,issue,enabled] at z
  rw [z]
  cases a <;> cases neg <;> cases v i <;> first | contradiction | rfl

end Rule30.LampStop.Quint.Formula
