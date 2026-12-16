import Rule30.DoubleRelayReelStationSirenAttempt

/-! A loss pattern is used only to describe interventions. There is
one compiled western program, independent of that pattern. In the
absence of faults every row is simply the unedited Rule 30 orbit. -/
namespace Rule30.DoubleRelay.Reel.Station.Siren
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

abbrev Faults := Nat → Bool

def course (x : Row) (f : Faults) (n t : Nat) : Row :=
  if t<span (f n) then attempt x (f n) t
  else course (back x (f n)) f (n+1) (t-span (f n))
termination_by t
decreasing_by have := length (f n);omega

def stage (x : Row) (f : Faults) : Nat → Row
  | 0 => x
  | k+1 => back (stage x f k) (f k)

def date (f : Faults) : Nat → Nat
  | 0 => 0
  | k+1 => date f k+span (f k)

def counted (f : Faults) : Nat → Nat
  | 0 => 0
  | k+1 => counted f k+hops (f k)

def sound (f : Faults) (t : Nat) := ∃n,t=date f n+910 ∧ f n=false

variable {x : Row} {i n t : Nat} {f : Faults}

theorem unedited (x : Row) (n t : Nat) : course x (fun _ => false) n t=run x t := by
  induction t using Nat.strongRecOn generalizing x n with
  | ind t ih =>
    rw [course]
    split
    · rfl
    rw [ih _ (by have := length false;omega),back,if_neg (by decide),←run_add,
      Nat.add_sub_of_le (by omega)]

theorem boundary (x : Row) (f : Faults) (n t : Nat) :
    course x f n (span (f n)+t)=course (back x (f n)) f (n+1) t := by
  rw [course,if_neg (by omega),Nat.add_sub_cancel_left]

theorem later (x : Row) (f : Faults) (n t : Nat) :
    course x f 0 (date f n+t)=course (stage x f n) f n t := by
  induction n generalizing t with
  | zero => rw [date,Nat.zero_add,stage]
  | succ n ih => rw [date,Nat.add_assoc,ih,boundary,stage]

theorem every (g : Live x busy i high true) (f : Faults) (n : Nat) :
    Live (stage x f n) busy (i+counted f n) high true := by
  induction n with
  | zero => exact g
  | succ n ih =>
    rw [stage,counted,←Nat.add_assoc]
    exact feedback ih _

theorem rounds (f : Faults) (n : Nat) : date f n=period*counted f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [date,counted,Nat.mul_add,ih,span]

theorem cover (f : Faults) (t : Nat) : ∃n,date f n≤t ∧ t<date f (n+1) := by
  induction t with
  | zero => exact ⟨0,Nat.le_refl _,by rw [date];have := length (f 0);omega⟩
  | succ t ih =>
    obtain ⟨n,a,b⟩ := ih
    by_cases h : t+1<date f (n+1)
    · exact ⟨n,by omega,h⟩
    exact ⟨n+1,by omega,by rw [date];have := length (f (n+1));omega⟩

theorem head (x : Row) (f : Faults) (n t : Nat) (l : t<668) :
    course x f n t sensor=run x t sensor := by
  rw [course,if_pos (by have := length (f n);omega),firstSamples _ _ _ l]

theorem seen (g : Live x busy i high true) (l : t<span (f n)) :
    observed (course x f n) t ↔ observed (attempt x (f n)) t := by
  apply barrier (e:=span (f n)) _ _ l
  · intro s u
    by_cases a : s<span (f n)
    · rw [course,if_pos a]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
    rw [boundary,head _ _ _ _ (by omega),continued]
  intro u
  rw [continued,(feedback g _).ready.blank]

theorem inside (g : Live x busy i high true) (l : t<span (f n)) :
    (observed (course x f n) t ↔ t=910 ∧ f n=false) ∧
    (lamp.fires (course x f n t) ↔ t=910 ∧ f n=false) := by
  refine ⟨(seen g l).trans (accept g l).1,?_⟩
  rw [course,if_pos l]
  exact (accept g l).2

theorem reading (g : Live x busy i high true) (l : t<span (f n)) :
    (observed (course x f 0) (date f n+t) ↔ t=910 ∧ f n=false) ∧
    (lamp.fires (course x f 0 (date f n+t)) ↔ t=910 ∧ f n=false) := by
  simp only [observed,Nat.add_assoc,later]
  exact inside (every g f n) l

theorem alarms (g : Live x busy i high true) (f : Faults) (t : Nat) :
    (observed (course x f 0) t ↔ sound f t) ∧ (lamp.fires (course x f 0 t) ↔ sound f t) := by
  obtain ⟨n,a,b⟩ := cover f t
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [date] at b
  have z := reading (f:=f) (n:=n) (t:=u) g (by omega)
  have r : observed (course x f 0) (date f n+u) ↔ sound f (date f n+u) := by
    constructor
    · intro h
      obtain ⟨rfl,d⟩ := z.1.mp h
      exact ⟨n,rfl,d⟩
    rintro ⟨j,e,d⟩
    rw [e]
    exact (reading (f:=f) (n:=j) (t:=910) g (by have := length (f j);omega)).1.mpr ⟨rfl,d⟩
  exact ⟨r,z.2.trans (z.1.symm.trans r)⟩

end Rule30.DoubleRelay.Reel.Station.Siren
