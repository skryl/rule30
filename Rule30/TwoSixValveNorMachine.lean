import Rule30.TwoSixValveNorPrime

/-!
Indefinitely many applications of the same schema. The sequence
of comparisons, including all their tap indices, is a function
of the two initial lengths and instruction count alone. Actual
completion times are obtained online.
-/
namespace Rule30.Two.Six.Valve.Nor.Register
open Ray.Field (Board Calibrated)
open Ray (Table)


def place (m d : Nat) : Nat → Layout
  | 0 => base m d
  | n+1 => (layer m (d+n)).next (place m d n)

inductive Run (s : Board) (m d a : Nat) : Nat → Nat → Prop where
  | start : Run s m d a 0 a
  | more {n t b} : Run s m d a n t →
    Layer.Run s (place m d n) (layer m (d+n)) t b → Run s m d a (n+1) b

variable {s : Board} {m d a b n u : Nat}

theorem valid (m d n : Nat) : (place m d n).Valid := by
  induction n with
  | zero => exact base_valid m d
  | succ n ih => exact Layer.valid _ ih

theorem run (h : Calibrated s) (m d a n : Nat) : ∃ b, Run s m d a n b := by
  induction n with
  | zero => exact ⟨_,.start⟩
  | succ n ih =>
    obtain ⟨t,x⟩ := ih
    obtain ⟨b,y⟩ := (layer m (d+n)).run h (valid m d n) t
    exact ⟨b,x.more y⟩

theorem Run.unique (e : Run s m d a n b) (g : Run s m d a n u) : b=u := by
  induction e generalizing u with
  | start => cases g;rfl
  | more _ x ih =>
    cases g with
    | more y z =>
      rw [←ih y] at z
      exact x.unique z

theorem Run.result (h : Calibrated s) (p : Table m) (c : Ray.State m)
    (eq : d=c.x+c.y+1) (l : Stores s (base m d) a (record p (Finite.initial c)))
    (e : Run s m d a n b) :
    Stores s (place m d n) b (record p (Pipe.active p c n)) ∧ a+n≤b := by
  induction e with
  | start => exact ⟨l,Nat.le_refl _⟩
  | @more n t b _ y ih =>
    obtain ⟨x,w,_⟩ := y.result h (valid m d n) ih.1
    have f := Finite.record p c n
    have r : (Pipe.active p c n).2.length=d+n := eq.symm ▸ f.2.2.2
    rw [←r,update p (Pipe.active p c n) f.2.2.1] at x
    refine ⟨?_,?_⟩
    · rw [r] at x
      rw [place,Pipe.active,Log.next_step]
      exact x
    have q := ih.2
    change t+size m (d+n+1)≤b at w
    unfold size Register.start at w
    omega

def flag (s : Board) (m d n b : Nat) := bit s b 0 ((place m d n).get (alarm m))

theorem Run.correct (h : Calibrated s) (p : Table m) (c : Ray.State m)
    (eq : d=c.x+c.y+1) (l : Stores s (base m d) a (record p (Finite.initial c)))
    (e : Run s m d a n b) :
    flag s m d n b=true ↔ Two.stopped p (iterateSource (Two.step p) c n) := by
  rw [flag,(e.result h p c eq l).1,halted,Pipe.active,(Finite.record p c n).1]
  rfl

end Rule30.Two.Six.Valve.Nor.Register
