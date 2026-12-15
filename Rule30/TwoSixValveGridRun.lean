import Rule30.TwoSixValveGridControl

/-!
No label or input-digit information enters the address recursion.
The same address formula holds after any sequence of interventions.
-/
namespace Rule30.Two.Six.Valve.Grid
open Ray (Table)
open Log (Entry)
open Cursor (Machine Ready)

variable {m : Nat}

def count (m i w : Nat) : Nat → Nat
  | 0 => i
  | n+1 => count m i w n+(m+3)+(w+n)+1

theorem closed (m i w n : Nat) :
    2*count m i w n=2*i+2*(n*(m+w+4))+n*(n-1) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have g : n*(n-1)+n=n*n := by
      cases n with
      | zero => rfl
      | succ n => simp only [Nat.add_sub_cancel, Nat.mul_succ]
    rw [count,Nat.add_sub_cancel,Nat.succ_mul n (m+w+4),Nat.succ_mul n n]
    omega

theorem count_tail (m i w n : Nat) :
    count m (i+(m+3)+w+1) (w+1) n=count m i w (n+1) := by
  induction n with
  | zero => simp [count]
  | succ n ih => rw [count,ih,count.eq_2 m i w (n+1)];omega

theorem width (u : Machine m) (e : Bool) : (step u e).layout.width=u.layout.width+1 :=
  rfl

theorem letters (u : Machine m) (e : Bool) :
    (step u e).layout.count=u.layout.count+(m+3)+u.layout.width+1 := rfl

theorem geometry (u : Machine m) (es : List Bool) :
    (es.foldl step u).layout.count=count m u.layout.count u.layout.width es.length ∧
    (es.foldl step u).layout.width=u.layout.width+es.length := by
  induction es generalizing u with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    have a := ih (step u e)
    simp only [List.foldl_cons,List.length_cons]; rw [a.1,a.2,letters,width,count_tail]
    omega

theorem edits {u : Machine m} {p : Table m} {z : Entry m}
    (h : Ready u p z) (es : List Bool) :
    Ready (es.foldl step u) p (es.foldl (Relay.next p) z) := by
  induction es generalizing u z with
  | nil => exact h
  | cons e es ih => exact ih (forward h e)

def advance (u : Machine m) := step u false

variable (p : Table m) (c : Ray.State m)

def state (n : Nat) := iterateSource advance (Cursor.engine p c) n

theorem ready (n : Nat) :
    Ready (state p c n) p (iterateSource (Finite.step p) (Finite.initial c) n) := by
  induction n with
  | zero => exact Cursor.set_up p c
  | succ n ih =>
    have a := forward ih false
    rw [Relay.next,Relay.unchanged] at a
    rw [state,Log.next_step,Log.next_step]
    exact a

def initialWidth := c.x+c.y+1
def initialCount := c.pc.val+1+initialWidth c

theorem layout (n : Nat) :
    (state p c n).layout.count=count m (initialCount c) (initialWidth c) n ∧
    (state p c n).layout.width=initialWidth c+n := by
  induction n with
  | zero =>
    have a := (Cursor.set_up p c).fit
    have b := a.count.trans (starts p c).limit
    have l := (Finite.record p c 0).2.2.2
    change (Finite.initial c).2.length=c.x+c.y+1 at l
    simp only [Log.raw,Log.labels,List.length_append,List.length_replicate,l] at b
    exact ⟨b,a.width.trans l⟩
  | succ n ih =>
    have h : state p c (n+1)=step (state p c n) false := Log.next_step ..
    rw [h,letters,width,ih.1,ih.2,count]
    omega

end Rule30.Two.Six.Valve.Grid
