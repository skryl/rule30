import Rule30.LampStopBorrowBellStream
import Rule30.LampStopBorrowPeriodicClock

/-!
Ultimately periodic operands give a periodic western exterior.
A separate finite-transient part may contain nonrepeating operands.
The detector remains the same on every tick of the infinite run.
-/
namespace Rule30.LampStop.Borrow.Bell

variable {f g : Source} {m n p : Nat}

theorem same (h : ∀k,f (n+k)=g (m+k)) : stream f n=stream g m := by
  have d (r : Nat) : build f n r=build g m r := by
    induction r generalizing n m with
    | zero => rfl
    | succ r ih =>
      rw [build,build,show f n=g m from h 0,ih (n:=n+1) (m:=m+1)]
      exact fun k => by simpa [Nat.add_assoc,Nat.add_comm 1] using h (k+1)
  funext i
  rw [stream,stream,d]

theorem fixed (l : 0<p) (h : ∀k,n≤k → f (k+p)=f k) :
    ∃b q : Nat,0<q ∧ b+q≤3^(28*(n+p)) ∧
      ∀i : Int,i≤ -28-↑b → stream f 0 (i-↑q)=stream f 0 i := by
  have e (k : Nat) := at_record (f:=f) (x:=stream f 0) (n:=0) (fun _ _ => rfl) k
  have d : ∀k,n≤k → ∀i : Int,i≤0 →
      run (stream f 0) (28*(k+p)) i=run (stream f 0) (28*k) i := by
    intro k r i u
    have z : stream f (k+p)=stream f k := same (fun v => by
      rw [show k+p+v=k+v+p by omega,h _ (by omega)])
    rw [e (k+p) i u,e k i u,Nat.zero_add,Nat.zero_add,z]
  simpa using Periodic.clocks (by decide : 0<28) l d

theorem clear (f : Source) (n : Nat) (i : Int) (l : 0<i) : stream f n i=false := by
  rw [stream,build,prepare,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem repeated (l : 0<p) (h : ∀k,n≤k → f (k+p)=f k) :
    let x := stream f 0
    (∃b q : Nat,0<q ∧ b+q≤3^(28*(n+p)) ∧ ∀i : Int,i≤ -28-↑b → x (i-↑q)=x i) ∧
    (∀i,0<i → x i=false) ∧
    (∀t,detector.fires (run x t) ↔ t%28=2 ∧ active (f (t/28))=true) := by
  refine ⟨fixed l h,clear _ _,fun t => ?_⟩
  simpa only [Nat.zero_add] using scan (x:=stream f 0) (n:=0) (f:=f) (fun _ _ => rfl) t

end Rule30.LampStop.Borrow.Bell
