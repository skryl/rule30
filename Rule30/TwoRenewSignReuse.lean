import Rule30.TwoRenewSignBank

/-!
The high bit of each newly written base-four value appears after
eleven ticks. Two ticks later it is the next actual command. Editing
that place bit changes the eventual zero signal exactly when the
old high digit and every higher place were zero.
-/
namespace Rule30.Two.Renewal.Sign
open Feedback.Five Feedback.Five.OutPort
open Routing.Op (LeftEq)
open Recurrent (toggle translate)

variable {a i k : Nat} {x y : Row}

theorem shifted (h : Armed x (bank a (i+k)) y) :
    Armed (start x i) (bank (a/4^i) k) y := by
  induction i generalizing x a with
  | zero => simpa [origin] using h
  | succ i ih =>
    rw [Nat.succ_add,bank] at h
    have r := ih h.next.1.next.1
    rw [Nat.div_div_eq_div_mul,←Nat.pow_succ'] at r
    rw [advance]
    exact r

theorem raw (x : Row) (i : Nat) (j : Int) :
    start x i j=run x (26*i) (j-18*i) := by
  rw [start,front,show 13*(2*i)=26*i by omega]
  congr 1;omega

theorem written (x : Row) (i : Nat) (j : Int) :
    close (start x i) j=run x (26*i+11) (j-18*i-11) := by
  have e : start x i=fun p => run x (26*i) (p-18*i) := funext (raw x i)
  rw [close,e,translate,←run_add]
  congr 1;omega

theorem reread (h : Armed x (bank a (i+(k+1))) y) :
    let u := start x i
    let d := low (a/4^i)
    let c := run x (26*i+11) (-18*i-7)
    opened u=d.val ∧ digit (close u)=minus d (u 0) ∧
    c=decide (2≤digit (close u)) ∧ run x (26*i+13) (-18*i-9)=c ∧
    run x (26*(i+1)) (-18*(i+1:Int))=admit d c := by
  have r := shifted h
  rw [bank] at r
  obtain ⟨p,v,q,_,t,_⟩ := pair r
  have e : close (start x i) 4=run x (26*i+11) (-18*i-7) := by
    rw [written];congr 1;omega
  have u : OutPort.step (start x i) 0=run x (26*i+13) (-18*i-9) := by
    have c : start x i=fun p => run x (26*i) (p-18*i) := funext (raw x i)
    rw [OutPort.step,c,translate,←run_add]
    congr 1;omega
  have w : next (start x i) 0=run x (26*(i+1)) (-18*(i+1:Int)) := by
    unfold next OutPort.step
    have c : start x i=fun p => run x (26*i) (p-18*i) := funext (raw x i)
    rw [c,translate,←run_add,translate,←run_add]
    congr 1 <;> omega
  dsimp only
  rw [←e,←u,←w,v]
  exact ⟨p,rfl,r.read.2.2.high,q,t⟩

def changedNext (x : Row) := OutPort.step (changed x)
def change (x : Row) (i : Nat) := toggle (run x (26*i+11)) (-18*i-7)

theorem single (x : Row) (i : Nat) (j : Int) :
    change x i j≠run x (26*i+11) j ↔ j= -18*i-7 :=
  Recurrent.toggle_one _ _ _

theorem aligned (x : Row) (i k : Nat) (j : Int) :
    start (changedNext (start x i)) k j=
      run (change x i) (15+26*k) (j-18*(i+(k+1:Int))) := by
  have p : toggle (close (start x i)) 4=fun j => change x i (j-(18*i+11)) := by
    funext j
    rw [toggle,written,change,toggle]
    simp only [show j-18*i-11=j-(18*i+11) by omega,
      show j=4 ↔ j-(18*i+11)= -18*i-7 by omega]
  rw [raw]
  unfold changedNext OutPort.step changed
  rw [p]
  have e : Ruler.frame (fun j => change x i (j-(18*i+11))) 2=
      fun j => run (change x i) 2 (j-(18*i+9)) := by
    funext z
    rw [Ruler.frame,translate]
    congr 1;omega
  rw [e,translate,←run_add,translate,←run_add]
  congr 1 <;> omega

theorem changed_pair {d : Digit} {ds : List Digit} (h : Armed x (d::check d::ds) y) :
    Armed (changedNext x) ds y ∧ changedNext x 0=admit d (!close x 4) := by
  obtain ⟨a,c⟩ := h.force
  have e := a.next
  rw [c,(pair h).2.2.1,marker] at e
  exact e

theorem switch (h : Armed x (bank a (i+(k+1))) y) (l : a<4^(i+(k+1))) :
    let u := start (changedNext (start x i)) k
    let v := start x (i+(k+1))
    LeftEq u y ∧ u 1=true ∧ (u 0≠v 0 ↔ a/4^i<2) := by
  have r := shifted h
  rw [bank] at r
  have m : a/4^i/4<4^k := by
    apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
    rw [Nat.pow_add,Nat.mul_comm,Nat.pow_succ] at l
    exact (Nat.div_lt_iff_lt_mul (by exact Nat.pow_pos (by decide))).mpr l
  obtain ⟨p,v⟩ := changed_pair r
  obtain ⟨u,e,g⟩ := terminal p m
  have z := (pair r).2.2.2.2.1
  have n : start x (i+(k+1))=start (next (start x i)) k := by
    rw [←advance]
    funext j
    have f : start x i=fun p => run x (26*i) (p-18*i) := funext (raw x i)
    rw [raw,raw,f,translate,←run_add]
    congr 1 <;> omega
  dsimp only
  refine ⟨u,g,?_⟩
  have f : Armed (next (start x i)) (bank (a/4^i/4) k) y := r.next.1.next.1
  rw [e,v,n,(arithmetic f m).2.1,z]
  unfold admit low
  dsimp only
  generalize a/4^i=d
  cases close (start x i) 4 <;> simp <;> omega

end Rule30.Two.Renewal.Sign
