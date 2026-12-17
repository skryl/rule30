import Rule30.ClockRecurrenceArithmetic

/-!
The information crossing the proved interface has a precise limit.
For every eventually periodic schedule, the flag sequence and the
whole prepared remainder, aligned at the flag, are periodic after
at most one extra lap. This says nothing about the wake east of it.
-/
namespace Rule30.ClockRecurrence

theorem value_add (p : Stream) (i n m : Nat) (b : Bool) :
    value p i (n+m) b=value p (i+n) m (value p i n b) := by
  induction n generalizing i b with
  | zero => simp [value]
  | succ n ih =>
    rw [show n+1+m=n+m+1 by omega,value,value,ih,show i+1+n=i+(n+1) by omega]

variable {p : Stream} {k m : Nat}

theorem Repeat.tail (h : Repeat p k m) {i : Nat} (hi : k≤i) :
    Repeat p i m := fun j hj => h j (by omega)

theorem Repeat.lap (h : Repeat p k m) (n : Nat) (b : Bool) :
    value p (k+m) n b=value p k n b := by
  induction n generalizing k b with
  | zero => rfl
  | succ n ih =>
    rw [value,value,h k (by omega),show k+m+1=k+1+m by omega,ih (h.tail (by omega))]

theorem third (f : Bool → Bool) (b : Bool) : f (f (f b))=f b := by
  cases b <;> cases l : f false <;> cases r : f true <;> simp only [l,r]

theorem Repeat.flag (h : Repeat p k m) (n : Nat) (b : Bool) :
    value p 0 (k+m+n+2*m) b=value p 0 (k+m+n) b := by
  have e := h.tail (show k≤k+m by omega)
  have f := h.tail (show k≤k+m+m by omega)
  have r : value p 0 (k+m+m+m) b=value p 0 (k+m) b := by
    rw [value_add p 0 (k+m+m) m,value_add p 0 (k+m) m,value_add p 0 k m]
    simp only [Nat.zero_add,e.lap,h.lap]
    exact third (value p k m) _
  rw [show k+m+n+2*m=k+m+m+m+n by omega,value_add p 0 (k+m+m+m) n,
    value_add p 0 (k+m) n,r,Nat.zero_add,Nat.zero_add,f.lap,e.lap]

theorem Repeat.interface (h : Repeat p k m) (a : Total p) (n : Nat) (b : Bool)
    (i : Int) (hi : i≤0) :
    let x := seed p 0 b
    let l := k+m+n
    move p 0 (l+2*m) x i=move p 0 l x i := by
  have g := (init p 0 b).run a
  by_cases z : i=0
  · subst i
    exact (g _).2.trans ((h.flag n _).trans (g _).2.symm)
  have q (t : Nat) : move p 0 t (seed p 0 b) i=ClockRecurrence.stock p t i := by
    have w := (g t).1 i (by omega)
    rwa [Nat.zero_add] at w
  have r := h.tail (show k≤k+m+n by omega)
  have s := h.tail (show k≤k+m+n+m by omega)
  dsimp only
  rw [q,q,show k+m+n+2*m=k+m+n+m+m by omega,s.stock,r.stock]

end Rule30.ClockRecurrence
