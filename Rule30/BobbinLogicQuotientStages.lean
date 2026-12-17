import Rule30.BobbinLogicQuotientRun

/-! Checkpoints and substitutions along the actual run. Every fitting
replacement register enters the remaining divisions on the same
two flanks. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Quotient
open Action (act below rep)
open Drift (Sends flat)
set_option Elab.async false

def stage (i j : Nat) (z w : Tape) (m : Nat) : State :=
  ⟨4, below (left (i+1+j) z) (flat (9*i+10)) ++ register m ++
    below (right (i+1+j) w) (start ++ clock i)⟩

private theorem split (i j : Nat) :
    stem (i+1+j) = (start ++ clock i) ++ (clock j ++ route) := by
  rw [show i+1+j=i+j+1 by omega,stem,clock,rep.add]
  simp only [clock,List.append_assoc]

private theorem width (i : Nat) : (start ++ clock i).length=9*i+10 := by
  rw [List.length_append,length_clock,show start.length=10 by rfl,Nat.add_comm]

theorem checkpoint (i j m : Nat) (z w : Tape) :
    turns (load (i+1+j) z w (5^(i+1)*m)) (9*i+10) = stage i j z w m := by
  have a : act (left (i+1+j) z) (flat (9*i+10))=start ++ clock i := by
    have h := (left_ok (i+1+j) z).1
    rw [length_dates,show 9*(i+1+j)+10=9*i+10+(9*j+9) by omega,Drift.flat.add,
      dates,split, List.append_assoc (start ++ clock i)] at h
    exact Reel.leading h (by rw [flat,List.length_replicate,width])
  have b : act (right (i+1+j) w) (start ++ clock i)=flat (9*i+10) := by
    have h := (right_ok (i+1+j) w).1
    rw [length_stem,show 9*(i+1+j)+9=9*i+10+(9*j+8) by omega,Drift.flat.add,split] at h
    exact Reel.leading h (by rw [flat,List.length_replicate,width])
  have h := reduced i m
  apply Eq.trans (Spool.held (m := 9*i+10) (by
    rw [←Drift.flat,Action.append,Action.append,a,h.1,b]))
  rw [←Drift.flat,Action.below.product,Action.below.product,Action.append,a,h.1,h.2]
  rfl

/-- At this date neither controller depends on the live register.
Replacing it by any other whole number of cells satisfying the same
divisibility condition selects the new digit and new quotient. -/
theorem resume (i j n : Nat) (z w : Tape) :
    turns (stage i j z w (5^j*n)) (9*j+9)=result (i+1+j) n z w := by
  rw [←checkpoint,←turns.add,←Nat.mul_assoc,←Nat.pow_add,
    show 9*i+10+(9*j+9)=9*(i+1+j)+10 by omega,run]

end Rule30.ForwardLoom.Bobbin.Fifo.Quotient
