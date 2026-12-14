import Rule30.RecurrentGate

/-!
An autonomous shift register. Its three entries are adjacent physical
sites. The next tick computes a Rule 30 gate directly on these entries.
The complement of the gate output occupies slot three on the next
visit. The other two slots shift and one of them is complemented.
-/
namespace Rule30.Recurrent
open Rule30.Packet Plan.Packed Routing Routing.Op Stride

def frame (x : Row) (k : Nat) : Row := fun i => run x (13*k) (i-6*(k:Int))

theorem translate (x : Row) (t : Nat) (a i : Int) :
    run (fun j => x (j-a)) t i = run x t (i-a) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [run,step,ih]
    congr 2 <;> omega

theorem frame_zero (x : Row) : frame x 0 = x := by funext i; simp [frame,run]

theorem frame_add (x : Row) (k n : Nat) :
    frame x (k+n) = frame (frame x k) n := by
  funext i
  unfold frame
  rw [Nat.mul_add,run_add,translate]
  congr 1
  omega

theorem frame_step (x : Row) (k : Nat) : frame x (k+1) = turn (frame x k) := by
  rw [frame_add]
  funext i
  simp [frame,turn]

variable {x : Row} {s : Phase}

theorem field (h : LeftEq x ground) (k : Nat) : LeftEq (frame x k) ground := by
  induction k with
  | zero => rwa [frame_zero]
  | succ k ih => rw [frame_step]; exact left ih

def advance (s : Phase) (k : Nat) : Phase := ⟨(s.val+k)%8, by omega⟩

theorem advance_succ (s : Phase) (k : Nat) : advance s (k+1) = advance s k + 1 := by
  apply Fin.ext
  change (s.val+(k+1))%8 = ((s.val+k)%8+1)%8
  omega

theorem advance_zero (s : Phase) : advance s 0 = s := by
  apply Fin.ext
  change (s.val+0)%8 = s.val
  omega

theorem Ready.after (h : Ready x s) (k : Nat) : Ready (frame x k) (advance s k) := by
  induction k with
  | zero => simpa only [frame_zero,advance_zero] using h
  | succ k ih =>
    rw [frame_step,advance_succ]
    exact ih.step

def time (k : Nat) := 13*k+3
def site (k : Nat) : Int := 71-6*(k:Int)

def inputs (x : Row) (k : Nat) := read (run x (time k)) (site k)
def gate (x : Row) (k : Nat) := run x (time k+1) (site k+1)

/-- One tick at the middle of the three sampled cells. -/
theorem local_gate (x : Row) (k : Nat) :
    gate x k = localRule (inputs x k).1 (inputs x k).2.1 (inputs x k).2.2 := by
  simp only [gate,run,step,inputs,read]
  congr 2 <;> omega

theorem read_frame (x : Row) (k : Nat) :
    inputs x k = read (run (frame x k) 3) 71 := by
  unfold frame
  simp only [inputs,read,time,frame,translate,run_add,site]
  rw [show 71-6*(k:Int)+1=71+1-6*k by omega, show 71-6*(k:Int)+2=71+2-6*k by omega]

theorem Ready.visible (h : Ready x s) (k : Nat) : inputs x k = values (advance s k) :=
  (read_frame _ _).trans (h.after k).read

theorem Ready.next (h : Ready x s) (k : Nat) :
    inputs x (k+1) = ((inputs x k).2.1, !(inputs x k).2.2, !(gate x k)) := by
  rw [local_gate,h.visible,h.visible,advance_succ,feedback]
  rfl

theorem Ready.period (h : Ready x s) (k : Nat) : inputs x (k+8) = inputs x k := by
  rw [h.visible,h.visible]
  congr 1
  apply Fin.ext
  unfold advance
  simp only
  omega

theorem Ready.visit (h : Ready x s) (k : Nat) (a b c : Bool) :
    ∃ j : Nat, j < 8 ∧ inputs x (k+j) = (a,b,c) := by
  obtain ⟨r,e⟩ := covers a b c
  let j := (r.val+8-(advance s k).val)%8
  refine ⟨j,by unfold j; omega,?_⟩
  rw [h.visible,← e]
  congr 1
  apply Fin.ext
  unfold j advance
  simp only
  omega

end Rule30.Recurrent
