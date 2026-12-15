import Rule30.DoubleRelaySlope

/-!
The mode decides how many actual DECY and INCY instructions occur
at each active group. The counters have no size bound. Only the
representative used to emit the labels is finite.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Slope
open Blocks (work center give)

def amount (n : Nat) (q : Bool) := if q then 2*n+1 else n
def level (a y : Nat) (q : Bool) : Config := ⟨if q then .base .first else .first,a,y⟩
def scan (a h : Nat) (q : Bool) : Config :=
  ⟨if q then .base .scan else .scan,a,amount h q⟩
def returnTo (n : Nat) (q : Bool) := level 0 (amount n q) q

def start : Part → Bool → Config
  | .debit a n b,q => level a (amount (sum n b) q) q
  | .credit r h,q => scan (r+1) h q
  | .finish,q => scan 0 0 q

def steps : Part → Bool → Nat
  | .debit _ (_+1) _,false => 3
  | .credit _ _,false => 4
  | .finish,_ => 2
  | _,_ => 5

def emit (k : Part) (q : Bool) := samples (steps k q) (start k q)

theorem arrival (n : Nat) (q : Bool) : start (Part.arrive n) q=scan n 0 q := by
  cases n <;> rfl

theorem command (a : Nat) (q b : Bool) :
    Run (level a (amount b.toNat q) q) (emit (center b) q) (scan a 0 (mix b q)) := by
  cases q <;> cases b <;> apply five <;>
    first | rfl | simp [advance,level,amount,Two.step,code,done,Two.stopped,liftOp,Fold.table]

theorem debit (a y : Nat) (q : Bool) :
    Run (level a (y+(if q then 4 else 2)) q) (emit work q) (level (a+1) y q) := by
  cases q
  · apply three <;>
      simp [samples,emit,start,steps,work,report,result,advance,level,amount,sum,
        Two.step,code,done,Two.stopped,liftOp,Fold.table]
  apply five <;>
    simp [samples,emit,start,steps,work,report,result,advance,level,amount,sum,
      Two.step,code,done,Two.stopped,liftOp,Fold.table]

theorem credit (a h : Nat) (q : Bool) :
    Run (scan (a+2) h q) (emit give q) (scan (a+1) (h+1) q) := by
  cases q
  · apply four <;>
      simp [samples,emit,start,steps,give,report,result,advance,scan,amount,
        Two.step,code,done,Two.stopped,liftOp,Fold.table]
  apply five <;>
    simp [samples,emit,start,steps,give,report,result,advance,scan,amount,
      Two.step,code,done,Two.stopped,liftOp,Fold.table] <;> omega

theorem finalCredit (h : Nat) (q : Bool) :
    Run (scan 1 h q) (emit Blocks.last q) (returnTo (h+1) q) := by
  cases q
  · apply four <;>
      simp [samples,emit,start,steps,Blocks.last,report,result,advance,scan,amount,returnTo,level,
        Two.step,code,done,Two.stopped,liftOp,Fold.table]
  apply five <;>
    simp [samples,emit,start,steps,Blocks.last,report,result,advance,scan,amount,returnTo,level,
      Two.step,code,done,Two.stopped,liftOp,Fold.table] <;> omega

theorem terminal (q : Bool) : Run (scan 0 0 q) (emit .finish q) (finish q) := by
  cases q <;> exact .more (by simp [done,scan,Two.stopped,code,liftOp,Fold.table])
    (.more (by simp [done,advance,scan,Two.stopped,Two.step,code,liftOp,Fold.table]) (.nil _))

theorem motion {k j : Part} (e : k.resume=some j) (q : Bool) :
    Run (start k q) (emit k.tiny q) (start j (k.out q)) := by
  cases k with
  | finish => contradiction
  | debit a n b =>
    cases n with
    | zero =>
      cases e
      rw [arrival,start,show sum 0 b=b.toNat by simp [sum]]
      exact command a q b
    | succ n =>
      cases e
      rw [start,show amount (sum (n+1) b) q=amount (sum n b) q+(if q then 4 else 2) by
        cases q <;> simp [amount,sum] <;> omega]
      exact debit _ _ _
  | credit r h =>
    cases r with
    | zero =>
      cases e
      rw [start,start,Part.half]
      exact finalCredit _ _
    | succ r =>
      cases e
      exact credit r h q

end Rule30.Two.Feedback.Five.Watch.Fold.Slope
