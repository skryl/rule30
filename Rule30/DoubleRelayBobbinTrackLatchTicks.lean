import Rule30.DoubleRelayBobbinTrackLatchThin

/-! Actual unary input to a finite sequential machine, with one true
tick per retained timestamp. Record all reports, including those on
quiet ticks before the next pulse. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Silence
open FiniteDriver
set_option Elab.async false

def ticks (f : Nat → Nat) (t : Nat) :=
  (List.range (t+1)).any (fun i => f i==t)

variable {f : Nat → Nat}

theorem at_date (h : Strict f) (i : Nat) : ticks f (f i)=true := by
  have b := grow h 0 i (Nat.zero_le _)
  simp only [ticks,List.any_eq_true,List.mem_range,beq_iff_eq]
  exact ⟨i,by omega,rfl⟩

theorem no_date (h : Strict f) (i t : Nat) (a : f i<t) (b : t<f (i+1)) :
    ticks f t=false := by
  apply Bool.eq_false_iff.mpr
  intro u
  simp only [ticks,List.any_eq_true,List.mem_range,beq_iff_eq] at u
  obtain ⟨j,_,rfl⟩ := u
  by_cases l : j≤i
  · have := grow h j i l
    omega
  have := grow h (i+1) j (by omega)
  omega

variable (m : Machine)

def state (f : Nat → Nat) (i : Nat) := m.history (ticks f) (f i)

def alarms (f : Nat → Nat) (i : Nat) :=
  ∃t,f i≤t ∧ t<f (i+1) ∧ m.run (ticks f) t=true

def fires (f : Nat → Nat) := ∃t,m.run (ticks f) t=true

theorem occurs (h : Strict f) (z : f 0=0) :
    fires m f ↔ ∃i,alarms m f i := by
  constructor
  · rintro ⟨t,e⟩
    have y (u : Nat) : ∃i,f i≤u ∧ u<f (i+1) := by
      induction u with
      | zero => exact ⟨0,by omega,by have := h 0;omega⟩
      | succ u ih =>
        obtain ⟨i,a,b⟩ := ih
        by_cases d : u+1<f (i+1)
        · exact ⟨i,by omega,d⟩
        exact ⟨i+1,by omega,by have := h (i+1);omega⟩
    obtain ⟨i,a,b⟩ := y t
    exact ⟨i,t,a,b,e⟩
  rintro ⟨_,t,_,_,e⟩
  exact ⟨t,e⟩

theorem segment (h : Strict f) (i n : Nat) (b : f i+n<f (i+1)) :
    (packet m (state m f i) (n+1)).1=m.history (ticks f) (f i+n+1) ∧
      ((packet m (state m f i) (n+1)).2=true ↔
        ∃t,f i≤t ∧ t<f i+n+1 ∧ m.run (ticks f) t=true) := by
  simp only [packet,Nat.add_sub_cancel]
  induction n with
  | zero =>
    simp only [wait,Nat.add_zero,Machine.history,at_date h,state]
    refine ⟨trivial,?_⟩
    constructor
    · intro g
      exact ⟨f i,Nat.le_refl _,Nat.lt_succ_self _,by rw [Machine.run,at_date h];exact g⟩
    rintro ⟨t,c,d,y⟩
    rw [show t=f i by omega,Machine.run,at_date h] at y
    exact y
  | succ n ih =>
    have v : ticks f (f i+n+1)=false := no_date h i _ (by omega) b
    obtain ⟨a,g⟩ := ih (by omega)
    rw [wait,←Nat.add_assoc (f i) n,Machine.history,a,v]
    refine ⟨rfl,?_⟩
    simp only [Bool.or_eq_true,g]
    constructor
    · rintro (⟨t,y,d,e⟩|e)
      · exact ⟨t,y,by omega,e⟩
      exact ⟨f i+n+1,by omega,by omega,by rw [Machine.run,v];exact e⟩
    rintro ⟨t,y,d,e⟩
    by_cases b : t<f i+n+1
    · exact Or.inl ⟨t,y,b,e⟩
    rw [show t=f i+n+1 by omega,Machine.run,v] at e
    exact Or.inr e

theorem next (h : Strict f) (i : Nat) :
    (packet m (state m f i) (f (i+1)-f i)).1=state m f (i+1) ∧
      ((packet m (state m f i) (f (i+1)-f i)).2=true ↔ alarms m f i) := by
  let d := f (i+1)-f i-1
  have p : f i+d+1=f (i+1) := by unfold d;have := h i;omega
  have q := segment m h i d (by omega)
  rw [show d+1=f (i+1)-f i by omega] at q
  rw [show f i+d+1=f (i+1) from p] at q
  exact q

end Rule30.DoubleRelay.Bobbin.Track.Latch.Silence
