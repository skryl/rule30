import Rule30.DoubleRelayDigitRound

/-!
The normalized quotient decreases independently of the label.
The clock is consequently common to all transition tables and all
inputs of the same magnitude before the final detector padding.
-/
namespace Rule30.Two.RelayDigit
open Feedback.Five (Device detector)

def last (p : Table) (j : Job) (q : Label) : Label :=
  if _a : j.done then q else last p j.next (j.apply p q)
termination_by j.rank
decreasing_by exact j.decreases (by simp_all)

theorem finalMap (p : Table) (j : Job) (q : Label) :
    (train p j).action (index q)=result p (index (last p j q)) := by
  rw [train,last]
  split
  · exact congrFun (Device.apply_map _) _
  rw [Device.apply_seq,action,finalMap p j.next]
termination_by j.rank
decreasing_by exact j.decreases (by simp_all)

theorem loadLaw (p : Table) (q : Label) (x y : Nat) (l : 0<x+y) :
    slots (.load x y)=y+1+slots (.pair (x+y) 0) ∧
    last p (.load x y) q=last p (.pair (x+y) 0) q := by
  induction y generalizing x with
  | zero =>
    cases x
    · omega
    rw [slots,last,dif_neg (by simp [Job.done]),dif_neg (by simp [Job.done])]
    exact ⟨rfl,rfl⟩
  | succ y ih =>
    have a : (Job.load x (y+1)).done=false := by cases x <;> rfl
    rw [slots,last,dif_neg (by rw [a];decide),dif_neg (by rw [a];decide),
      show x+(y+1)=x+1+y by omega]
    have h := ih (x+1) (by omega)
    exact ⟨by change 1+slots (.load (x+1) y)=_;omega,h.2⟩

theorem pairLaw (p : Table) (q : Label) (n u : Nat) :
    slots (.pair n u)=n/2+3+slots (work (u+n/2)) ∧
    last p (.pair n u) q=last p (work (u+n/2)) (advance p (low n) q) := by
  induction n using Nat.strongRecOn generalizing u with
  | ind n ih =>
    rcases n with _|(_|n)
    · rw [slots,last,dif_neg (by simp [Job.done]),dif_neg (by simp [Job.done])]
      exact ⟨rfl,rfl⟩
    · rw [slots,last,dif_neg (by simp [Job.done]),dif_neg (by simp [Job.done])]
      exact ⟨rfl,rfl⟩
    rw [slots,last,dif_neg (by simp [Job.done]),dif_neg (by simp [Job.done]),show u+(n+2)/2=u+1+n/2 by omega,
      show low (n+2)=low n by unfold low;rw [show (n+2)%2=n%2 by omega]]
    have h := ih n (by omega) (u+1)
    exact ⟨by change 1+slots (.pair n (u+1))=_;omega,h.2⟩

def evaluate (p : Table) (w : Nat) (q : Label) := last p (work w) q

theorem empty (p : Table) (q : Label) : evaluate p 0 q=q ∧ slots (work 0)=1 := by
  rw [evaluate,last,slots,dif_pos (by decide),dif_pos (by decide)];exact ⟨rfl,rfl⟩

theorem update (p : Table) (w : Nat) (q : Label) (l : 0<w) :
    evaluate p w q=evaluate p (w/2) (advance p (low w) q) ∧
    slots (work w)=w+4+w/2+slots (work (w/2)) := by
  have a := loadLaw p q 0 w (by omega)
  have b := pairLaw p q w 0
  rw [Nat.zero_add] at a b
  exact ⟨a.2.trans b.2,by unfold work at *;omega⟩

variable {p : Table} {w d : Nat} {q : Label} {z : Row}

theorem Active.pulse (a : Active p (work w) q d z) (t : Nat) :
    detector.fires (run z t) ↔ t=13*extent (work w) d+4 ∧ p.accept (evaluate p w q)=true := by
  obtain ⟨x,h,rfl⟩ := a
  rw [h.pulse,finalMap,result,identify,evaluate]
  split <;> simp_all

theorem pulse (p : Table) (w : Nat) (q : Label) (t : Nat) :
    detector.fires (run ((encoding p).row (input w q)) t) ↔
      t=13*size p w+4 ∧ p.accept (evaluate p w q)=true := (active p w q).pulse t

theorem classification (p : Table) (w : Nat) (q : Label) :
    Halts (Two.step (program p)) (stopped (program p)) (entry w q) ↔
      p.accept (evaluate p w q)=true := by
  rw [realizes]
  simp only [Detector.eventually,pulse,exists_eq_left]

theorem linear (w : Nat) : slots (work w)≤7*w+1 := by
  induction w using Nat.strongRecOn with
  | ind w ih =>
    by_cases h : w=0
    · rw [h,(empty neutral (false,false)).2];omega
    have a := (update neutral w (false,false) (by omega)).2
    have b := ih (w/2) (by omega)
    omega

end Rule30.Two.RelayDigit
