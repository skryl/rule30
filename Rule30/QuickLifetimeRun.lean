import Rule30.QuickLifetimeRead

/-!
An unmodified epoch toggles the stored bit and makes a second copy.
The report gap determines the bit and conversely. A write at any
epoch changes every later report in a run without further writes.
-/
namespace Rule30.Quick.Lifetime

def value (v : Bool) (k : Nat) := if k%2=0 then v else !v
def event (v : Bool) (k : Nat) := 15*k+slot (value v k)
def distance (v : Bool) := if v then 23 else 7

theorem toggle (v : Bool) (k : Nat) : value v (k+1)=(!value v k) := by
  unfold value
  split <;> split <;> simp_all <;> omega

theorem gap (v : Bool) (k : Nat) : event v (k+1)=event v k+distance (value v k) := by
  unfold event
  rw [toggle]
  cases value v k <;> simp [slot,distance] <;> omega

theorem range (v : Bool) : slot v<15 := by cases v <;> decide

variable {v : Bool} {u : Row}

theorem holds (h : Stored v u) (k : Nat) : Stored (value v k) (run u (15*k)) := by
  induction k with
  | zero => rw [Nat.mul_zero];exact h
  | succ k ih =>
    rw [Nat.mul_succ,run_add,toggle]
    exact (reset ih).1

theorem copies (h : Stored v u) (y : u 9=v) (k : Nat) :
    run u (15*k) 7=value v k ∧ run u (15*k) 9=value v k := by
  refine ⟨data (holds h k),?_⟩
  cases k with
  | zero => rw [Nat.mul_zero];exact y
  | succ k =>
    rw [Nat.mul_succ,run_add,toggle]
    exact (reset (holds h k)).2

theorem traffic (h : Stored v u) (t : Nat) : Reading (value v (t/15)) (run u t) (t%15) := by
  have m := read (holds h (t/15)) (t%15) (by omega)
  rw [←run_add,show 15*(t/15)+t%15=t by omega] at m
  exact m

theorem report (h : Stored v u) (t : Nat) :
    lamp.fires (run u t) ↔ t=event v (t/15) := by
  rw [(traffic h t).2.1,event]
  omega

theorem hit (h : Stored v u) (k : Nat) :
    lamp.fires (run u (event v k)) ∧ run u (event v k) 8=value v (k+1) := by
  rw [event,run_add,toggle]
  have g := read (holds h k) (slot (value v k)) (range _)
  exact ⟨g.2.1.mpr rfl,g.2.2.2 (Or.inr rfl)⟩

theorem through (h : Stored v u) (k : Nat) :
    let z := run u (15*k)
    run z 1 8=(!z 7) ∧ run z (slot (z 7)) 8=run z 15 7 ∧ run z 15 7=run z 15 9 := by
  have p := holds h k
  have a := data p
  dsimp only
  rw [a,data (reset p).1,(reset p).2]
  exact ⟨(read p 1 (by decide)).2.2.2 (Or.inl rfl),
    (read p _ (range _)).2.2.2 (Or.inr rfl),rfl⟩

theorem intervene (h : Stored v u) (k : Nat) (w : Bool) :
    let z := change (run u (15*k)) w
    Stored w z ∧ (∀ t, lamp.fires (run z t) ↔ t=event w (t/15)) ∧
    ∀ j, lamp.fires (run z (event w j)) ∧ run z (event w j) 8=value w (j+1) := by
  have p := update (holds h k) w
  exact ⟨p,report p,hit p⟩

theorem exclusive (h : Stored v u) (k j : Nat) :
    let z := run u (15*k)
    lamp.fires (run (change z true) (event true j)) ∧
    ¬lamp.fires (run (change z false) (event true j)) ∧
    lamp.fires (run (change z false) (event false j)) ∧
    ¬lamp.fires (run (change z true) (event false j)) := by
  obtain ⟨_,t,m⟩ := intervene h k true
  obtain ⟨_,f,n⟩ := intervene h k false
  refine ⟨(m j).1,?_,(n j).1,?_⟩
  · rw [f,show event true j/15=j by unfold event;have := range (value true j);omega]
    unfold event value
    split <;> simp [slot]
  rw [t,show event false j/15=j by unfold event;have := range (value false j);omega]
  unfold event value
  split <;> simp [slot]

end Rule30.Quick.Lifetime
