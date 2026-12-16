import Rule30.PentaSplicePass

namespace Rule30.Penta.Splice
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Held packet)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {b c d e p : Bool}

theorem record {r : Row} (h : Held x r (state d)) : x 7=d :=
  (h.data 7 (by decide)).symm.trans (by cases d <;> rfl)

theorem pins (h : readyIn x p b d y) : x (-1)=b ∧ x 7=d := by
  have a := readied (Dense.shielded (q:=Five.code b)
    ((show ∀z : Bool,Dense.safe (Five.code z)=true by decide +kernel) b)) h.base
  exact ⟨(a.1 18 (by change 18<19;decide)).symm.trans (by cases b <;> rfl),record h⟩

theorem mode (h : readyIn x p b d y) : run x 13 (-17)=p := by
  have a := fed h (b || d)
  rw [actual h] at a
  have j := readied (Dense.shielded (safe p (b || d))) a.1
  exact (j.1 5 (by change 5<19;decide)).symm.trans (by cases p <;> cases b <;> cases d <;> rfl)

def edit (x : Row) (c : Bool) : Row := fun j => if j= -4 then c else run x 13 j


theorem identify (x : Row) (c : Bool) : set x c=fun j => edit x c (j-3) := by
  funext i
  rw [edit,set]
  by_cases e : i= -1
  · subst i;rfl
  rw [if_neg e,if_neg (by omega),entry]
  change run x 13 (i+3-6)=_
  congr 1 <;> omega

theorem causal (h : readyIn x p b d y) :
    run x 13 (-4)=(b || d) ∧ run x 13 (-17)=p ∧ run x 65 (-20)=op p b d ∧
    ∀c,run (edit x c) 52 (-20)=result p c := by
  refine ⟨query h,mode h,record (output h),?_⟩
  intro c
  have t := record (accept h c)
  rw [identify,Recurrent.frame,Recurrent.translate] at t
  exact t


end Rule30.Penta.Splice
