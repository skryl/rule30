import Rule30.WatchHeadRoute

/-!
At the nearer of the two possible addresses the same clock performs
a Toffoli gate for every depth. All higher rays return. The target
and every lower ray are independent inputs.
-/
namespace Rule30.HeadRoute
open Ruler (frame origin same front add)
open HeadContact (probe write Reaches Stops)

def Loaded (a b : Bool) (i : Nat) (x : Row) :=
  ∀ k>ray i, x k=command a b k

def apply (a b z : Bool) := z ^^ (a && b)

variable {a b : Bool} {x y : Row} {i : Nat}

theorem clear (a b : Bool) (i : Nat) : command a b (ray i)=false := by
  have := positive i
  exact (fields _ _).2.2.2 _ (.inl (by unfold ray;omega))

theorem Loaded.controls (h : Loaded a b i x) : x 0=true ∧ x 1=a ∧ x 2=b := by
  have := positive i
  rw [h _ (by unfold ray;omega),h _ (by unfold ray;omega),h _ (by unfold ray;omega)]
  exact ⟨rfl,rfl,rfl⟩

/-- Equality on the strict upper rays fixes how the bit changes
at every tick, even if the target and all lower data differ. -/
theorem change {j : Int} (h : ∀ k>j, x k=y k) (t : Nat) :
    frame x t j=(x j ^^ y j ^^ frame y t j) := by
  by_cases u : x j=y j
  · have z : ∀ k≥j, x k=y k := by
      intro k hk
      by_cases v : k=j
      · rwa [v]
      exact h k (by omega)
    simp [u,same z t j (Int.le_refl _)]
  have d := (front (j:=j) (x:=x) (y:=y) ⟨u,h⟩ t).1
  exact (show ∀ r s t w : Bool, r≠s → t≠w → t=(r ^^ s ^^ w) by decide)
    _ _ _ _ u d

theorem Loaded.compare (h : Loaded a b i x) (t : Nat) :
    frame x t (ray i)=(x (ray i) ^^ frame (command a b) t (ray i)) := by
  rw [change h,clear];simp

theorem launch (a b : Bool) (i : Nat) :
    frame (command a b) (spacing i) (ray i)=(a && b) := by
  have u := select a b i
  cases p : (a && b)
  · rw [selected,p,if_neg (by decide)] at u
    rw [u.2 _ (by omega),clear]
  rw [selected,p,if_pos (by decide)] at u
  exact (show ∀ z : Bool, z≠false → z=true by decide) _ (by rw [←clear a b i];exact u.1)

/-- The actual physical record at the next visit, with both
independent data controls restored. -/
theorem Loaded.gate (h : Loaded a b i x) :
    frame x (spacing i) (ray i)=apply a b (x (ray i)) := by
  rw [h.compare,launch];rfl

theorem Loaded.back (h : Loaded a b i x) :
    Loaded a b i (frame x (spacing i)) := by
  have k : selected a b i≤ray i := by unfold selected;split <;> omega
  intro j hj
  exact (same (a:=ray i+1) (fun q u => h q (by omega)) _ j (by omega)).trans
    ((select a b i).2 j (by omega))

theorem Loaded.always (h : Loaded a b i x) (m : Nat) :
    Loaded a b i (frame x (spacing i*m)) := by
  induction m with
  | zero => rwa [Nat.mul_zero,origin]
  | succ m ih => rw [Nat.mul_succ,add];exact ih.back

theorem Loaded.repeat (h : Loaded a b i x) (m : Nat) :
    let y := frame x (spacing i*m)
    y 0=true ∧ y 1=a ∧ y 2=b ∧
    frame x (spacing i*(m+1)) (ray i)=apply (y 1) (y 2) (y (ray i)) := by
  obtain ⟨r,u,v⟩ := (h.always m).controls
  refine ⟨r,u,v,?_⟩
  dsimp only
  rw [Nat.mul_succ,add,u,v,(h.always m).gate]

theorem Loaded.bit (h : Loaded a b i x) (m : Nat) :
    frame x (spacing i*m) (ray i)=(x (ray i) ^^ (a && b && decide (m%2=1))) := by
  induction m with
  | zero => simp [origin]
  | succ m ih =>
    rw [Nat.mul_succ,add,(h.always m).gate,ih,apply]
    by_cases q : m%2=0
    · simp [q,show (m+1)%2=1 by omega]
    simp [show m%2=1 by omega,show (m+1)%2=0 by omega]

/-- Every finite precision of the lower payload is recoverable.
It may change between the two indicated endpoints. -/
theorem Loaded.payload (h : Loaded a b i x) (w : Nat) (j : Int) (hj : ray i-↑w<j) :
    frame x (spacing i*2^w) j=x j := by
  have g : ∀ k<0, Cascade.frame x (ray i) (0+spacing i) k=
      Cascade.frame x (ray i) 0 k := by
    intro k hk
    have eq := (h.back (ray i-k) (by omega)).trans (h (ray i-k) (by omega)).symm
    simpa [Cascade.frame,frame,run,show ray i+↑(spacing i)-k=ray i-k+↑(spacing i)
      from by omega] using eq
  have p := Cascade.repeat_from_tail x _ _ _ g w 0 (ray i-j) (by omega)
  rw [Nat.zero_add,Nat.zero_add,Cascade.frame,Cascade.frame,
    show ray i+↑(spacing i*2^w:Nat)-(ray i-j)=j+↑(spacing i*2^w:Nat) by omega,
    show ray i+↑(0:Nat)-(ray i-j)=j by omega] at p
  exact p

/-- One fixed three-cell seed works at every address at once. -/
theorem bank (a b : Bool) (i m : Nat) :
    Loaded a b i (frame (command a b) (spacing i*m)) ∧
    frame (command a b) (spacing i*m) (ray i)=(a && b && decide (m%2=1)) := by
  have h : Loaded a b i (command a b) := fun _ _ => rfl
  exact ⟨h.always m,by rw [h.bit,clear];simp⟩

theorem distance (a b : Bool) (i : Nat) :
    (train a b).distance i=if a && b then gap i else gap i+2 := by
  have q := address a b i
  rw [HeadContact.Train.ray,show (train a b).site=0 by rfl,selected,ray] at q
  cases v : (a && b) <;> simp [v] at q ⊢ <;> omega

/-- At the same launch the choice steers the physical first hit by
two rays. No time or address is supplied to the pair test. -/
theorem stop (a b : Bool) (i m : Nat) :
    Stops (frame (command a b) (spacing i*(2*m+1))) 0
      (if a && b then gap i else gap i+2) := by
  have k := (train a b).stop i m
  rw [HeadContact.Train.phase,distance,←Nat.mul_assoc] at k
  rw [spacing,Nat.pow_succ,Nat.mul_comm (2^i)]
  exact k

end Rule30.HeadRoute
