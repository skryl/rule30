import Rule30.DoubleLiveRouteDrainCore

/-!
A closed return with a real increment. Attach copies of 010 to the
sparse X countdown, one per supplied Y bead. At zero the first frame
is blank and the remaining 10 is exactly a unit of X. This makes the
next X test positive again. Positive X uses two frames and consumes
the unit. Both paths restore the same family of rows.
-/
namespace Rule30.Two.Bounce
open Double.Live
open Drain (ys yMore taps carry)

private def reserve : Nat → List Bool
  | 0 => []
  | f+1 => false::true::false::reserve f

private def units : Nat → List Bool → List Bool
  | 0, t => t
  | i+1, t => true::false::units i t

/-- The constructor concatenates x copies of 10 with f copies of 010.
It never computes a comparison, remainder, exit or path. -/
def word (i f : Nat) := units i (reserve f)

def xs (i f : Nat) : Train := fun k =>
  decide (k%2=1) && (word i f)[k/2]?.getD false

private theorem reserve_at (f n : Nat) :
    (reserve f)[n]?.getD false=decide (n<3*f ∧ n%3=1) := by
  induction f generalizing n with
  | zero => simp [reserve]
  | succ f ih =>
    match n with
    | 0 => rw [decide_eq_false (by omega)];rfl
    | 1 => rw [decide_eq_true (by omega)];rfl
    | 2 => rw [decide_eq_false (by omega)];rfl
    | n+3 =>
      rw [reserve,List.getElem?_cons_succ,List.getElem?_cons_succ,
        List.getElem?_cons_succ,ih]
      simp only [show n+3<3*(f+1) ↔ n<3*f by omega,show (n+3)%3=n%3 by omega]

theorem at_frame (i f n : Nat) :
    (word i f)[n]?.getD false=decide
      ((n<2*i ∧ n%2=0) ∨ (2*i≤n ∧ n<2*i+3*f ∧ (n-2*i)%3=1)) := by
  induction i generalizing n with
  | zero => simp [word,units,reserve_at]
  | succ i ih =>
    match n with
    | 0 => rw [decide_eq_true (by omega)];rfl
    | 1 => rw [decide_eq_false (by omega)];rfl
    | n+2 =>
      rw [word,units,List.getElem?_cons_succ,List.getElem?_cons_succ,← word,ih]
      simp only [show n+2<2*(i+1) ↔ n<2*i by omega,show (n+2)%2=n%2 by omega,
        show 2*(i+1)≤n+2 ↔ 2*i≤n by omega,show n+2<2*(i+1)+3*f ↔ n<2*i+3*f by omega,
        show n+2-2*(i+1)=n-2*i by omega]

theorem even (i f n : Nat) : xs i f (2*n)=false := by simp [xs]

theorem first (i f : Nat) : xs i f 1=decide (0<i) := by
  cases i with
  | zero => cases f <;> rfl
  | succ i => rw [decide_eq_true (by omega)];rfl

theorem third (i f : Nat) : xs (i+1) f 3=false := by rfl

theorem lower (i f : Nat) : drop (xs (i+1) f) 4=xs i f := by
  funext k
  simp only [drop,xs,show (4+k)%2=k%2 by omega,show (4+k)/2=k/2+2 by omega,
    word,units,List.getElem?_cons_succ]

theorem raise (f : Nat) : drop (xs 0 (f+1)) 2=xs 1 f := by
  funext k
  simp only [drop,xs,show (2+k)%2=k%2 by omega,show (2+k)/2=k/2+1 by omega,
    word,units,reserve,List.getElem?_cons_succ]

theorem skip (f : Nat) : drop (xs 0 f) 6=xs 0 (f-1) := by
  funext k
  cases f with
  | zero => simp [drop,xs,word,units,reserve]
  | succ f =>
    simp only [drop,xs,show (6+k)%2=k%2 by omega,show (6+k)/2=k/2+3 by omega,
      word,units,reserve,List.getElem?_cons_succ,Nat.add_sub_cancel]

def job (i j w : Nat) : Job where
  b := xs i (j+1)
  c := ys j
  bound := 4*i+6*(j+1)
  word := w ||| 1
  stopB k l := by
    rw [xs,at_frame,decide_eq_false (show ¬((k/2<2*i ∧ k/2%2=0) ∨
      (2*i≤k/2 ∧ k/2<2*i+3*(j+1) ∧ (k/2-2*i)%3=1)) by omega),Bool.and_false]
  stopC k l := decide_eq_false (by omega)

/-- The reserve only needs to last through the remaining Y tests. -/
def Ready (i j : Nat) (z : Row) :=
  ∃ f, j<f ∧ Fits z (xs i f) (ys j) ∧ z 1=true

def accept (i j : Nat) :=
  (j<2*i ∧ j%2=0) ∨ (2*i≤j ∧ (j-2*i)%3=1)

variable {z : Row} {i j : Nat}

theorem Ready.fires (h : Ready i j z) (t : Nat) :
    (detector false).fires (run z t) ↔ t=128*j+123 ∧ accept i j := by
  obtain ⟨f,l,h,_⟩ := h
  rw [h.event]
  simp only [xs,at_frame,ys,unary,Bool.and_eq_true,decide_eq_true_eq,
    decide_eq_false_iff_not,accept]
  constructor
  · rintro ⟨n,_,⟨a,b⟩,u,_,v⟩
    omega
  rintro ⟨_,g⟩
  refine ⟨2*j+1,by omega,⟨by omega,by omega⟩,by omega,?_,by omega⟩
  rw [decide_eq_false (by omega),Bool.false_and]

theorem Ready.quiet (h : Ready i j z) (t : Nat) (l : t<128*j+123) :
    ¬(detector false).fires (run z t) := by rw [h.fires];omega

private theorem dropY (n j : Nat) : drop (ys (j+n)) (2*n)=ys j := by
  funext k
  simp only [drop,ys,unary,show (2*n+k)/2≤j+n ↔ k/2≤j by omega]

theorem Ready.y (h : Ready i j z) : yMore z=decide (0<j) := by
  obtain ⟨f,_,h,_⟩ := h
  rw [yMore,(taps h (even i f 0) (even i f 1) (by simp [ys,unary])
    (by simp [ys,unary])).1,Bool.not_not]
  rfl

theorem Ready.x (h : Ready i j z) : run z 122 1=decide (0<i) := by
  obtain ⟨_,_,h,_⟩ := h
  exact (Route.first h 1).trans (first _ _)

theorem Ready.middle (h : Ready (i+1) (j+1) z) :
    ∃ f, Fits (run z 128) (drop (xs (i+1) f) 2) (ys j) := by
  obtain ⟨f,_,h,_⟩ := h
  have a := h.after 2
  rw [dropY 1 j] at a
  exact ⟨f,a⟩

theorem Ready.extra (h : Ready (i+1) (j+1) z) :
    yMore (run z 128)=decide (0<j) := by
  obtain ⟨f,a⟩ := h.middle
  rw [yMore,(taps a (even _ _ 1) (even _ _ 2)
    (by simp [ys,unary]) (by simp [ys,unary])).1,Bool.not_not]
  rfl

/-- The zero path restores the same layout with X incremented. -/
theorem credit (h : Ready 0 (j+1) z) : Ready 1 j (run z 128) := by
  obtain ⟨f,l,h,_⟩ := h
  cases f with
  | zero => omega
  | succ f =>
    have a := h.after 2
    rw [raise,dropY 1 j] at a
    have b := carry h 1 (by simp [ys,unary])
    rw [first] at b
    exact ⟨f,by omega,a,b⟩

/-- Positive X pays for a second decrement of Y. -/
theorem debit (h : Ready (i+1) (j+2) z) : Ready i j (run z 256) := by
  obtain ⟨f,l,h,_⟩ := h
  have a := h.after 4
  rw [lower,dropY 2 j] at a
  have b := carry h 3 (by simp [ys,unary])
  rw [third] at b
  exact ⟨f,by omega,a,b⟩

/-- One full recharge cycle consumes three Y units and closes at X=0. -/
theorem cycle (h : Ready 0 (j+3) z) : Ready 0 j (run z 384) := by
  rw [show 384=128+256 by decide,run_add]
  exact debit (credit h)

theorem cycles (k : Nat) (h : Ready 0 (j+3*k) z) :
    Ready 0 j (run z (384*k)) := by
  induction k generalizing z with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,run_add]
    rw [Nat.mul_succ,← Nat.add_assoc] at h
    exact ih (cycle h)

end Rule30.Two.Bounce
