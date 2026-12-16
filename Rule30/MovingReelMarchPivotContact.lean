import Rule30.MovingReelMarchPivotFinite

/-!
The same repeated command yields recurring high control pulses
or no such pulses, depending on the pair. Changing the control
cell once distinguishes *all* later returned pairs, even with
arbitrary subsequent instructions.
-/
namespace Rule30.MovingReel.March.Pivot
open Echo (Has)
open Center.Reverse (word)
open ForwardLoom.Braid (view view_run)

def clock : Plan := fun _=>⟨true,0⟩

variable (n : Nat) (x y : Bool)

theorem frameTime : elapsed clock n=52+371*n ∧ shift clock n=26+169*n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [elapsed,shift,ih.1,ih.2]
    simp [ticks,offset,clock] <;> omega

theorem control :
    run (boot clock x y) (293+371*n) (-131-169*(n:Int))=
      ((pair clock x y n).1 && !(pair clock x y n).2) := by
  have e := header clock n x y
  rw [commandRow,frame,view_run,view,view,←run_add,(frameTime n).1,(frameTime n).2,
    show 52+371*n+(241+52*(clock n).delay)=293+371*n by unfold clock;dsimp;omega,
    show -(↑(26+169*n:Nat):Int)+(-104-26*((clock n).delay:Int)+ -1)= -131-169*(n:Int)
      by unfold clock;dsimp;omega] at e
  rw [e]
  rcases pair clock x y n with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem phasePair : pair clock false false n=(decide (n%3=2),decide (n%3=1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pair,ih]
    rcases show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega with h|h|h
    · rw [h,show (n+1)%3=1 by omega];rfl
    · rw [h,show (n+1)%3=2 by omega];rfl
    · rw [h,show (n+1)%3=0 by omega];rfl

theorem pulse :
    run (boot clock false false) (293+371*n) (-131-169*(n:Int))=true ↔ n%3=2 := by
  rw [control,phasePair]
  simp;omega

theorem quiet :
    run (boot clock true true) (293+371*n) (-131-169*(n:Int))=false := by
  have h : pair clock true true n=(true,true) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pair,ih];rfl
  rw [control,h]
  rfl

set_option exponentiation.threshold 900 in
theorem background :
    ∃s r : Nat,0<r ∧ s+r≤2^(2*elapsed clock 1) ∧
      ∀a b j,j≤(-1:Int)-edge clock 1-s → boot clock a b (j-r)=boot clock a b j :=
  periodic clock 0 1 (by decide) rfl

variable (p : Plan)

def trial (p : Plan) (n : Nat) (x y : Bool) : Nat → Row
  | 0 => station (altered p n x y) 5
  | k+1 => advance (trial p n x y k) (p (n+1+k))

theorem persists (k : Nat) :
    Echo.West (trial p n x y k) (rail (skip p (n+1+k))) ∧
      ∃u v,Has (trial p n x y k) (Duo.live u v) ∧ (u,v)≠pair p x y (n+1+k) := by
  induction k with
  | zero =>
    have h := veto p n x y
    refine ⟨h.1,_,_,h.2,?_⟩
    rw [Nat.add_zero,pair]
    exact distinct _ _ _
  | succ k ih =>
    obtain ⟨f,u,v,g,d⟩ := ih
    have e := round (readyAt p (n+1+k) f) g
    refine ⟨e.1,_,_,e.2,?_⟩
    rw [Nat.add_succ (n+1) k,pair]
    intro h
    have t := congrArg (fun w=>inverse (p (n+1+k)).bit w.1 w.2) h
    simp only [recover] at t
    exact d t

theorem mismatch (k : Nat) :
    word (trial p n x y k) 0 24≠word (frame (boot p x y) p (n+1+k)) 0 24 := by
  obtain ⟨_,u,v,g,d⟩ := persists n x y p k
  have h := (recurrence p (n+1+k) x y).2
  change word _ 0 24=Fifo.pair u v at g
  change word _ 0 24=Fifo.pair _ _ at h
  rw [g,h]
  revert d
  rcases pair p x y (n+1+k) with ⟨a,b⟩
  cases u <;> cases v <;> cases a <;> cases b <;> decide +kernel

end Rule30.MovingReel.March.Pivot
