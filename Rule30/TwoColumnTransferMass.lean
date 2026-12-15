import Rule30.TwoColumnTransferPump

/-!
Above the starting sum, take the last visit to each level before
the peak. At the next two steps the sum has to be larger, so the
visit must be an increment with the opposite counter empty.
-/
namespace Rule30.Two.Column.Path.Transfer
open Reach
open Ray (Table Label State)
open Route (swapped exchange)
variable {m : Nat} {p : Table m} {s : State m} {h b i t : Nat} {q r : Label m}
variable {k j n d T : Nat}

variable {v : State m} {z : Label m}

theorem unit (p : Table m) (s : State m) : mass (step p s)≤mass s+1 := by
  cases g : p s.pc <;> simp [step,mass,g] <;> (try split <;> simp) <;> omega

theorem cross (p : Table m) (s : State m) (g : mass s≤k)
    (e : k≤mass (stateAt p s n)) : ∃ i, event p s n i k := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,Nat.le_antisymm g e,fun i r l => by omega⟩
  | succ n ih =>
    by_cases b : mass (stateAt p s (n+1))=k
    · exact ⟨n+1,Nat.le_refl _,b,fun i r l => by omega⟩
    have u := unit p (stateAt p s n)
    rw [← Height.last] at u
    obtain ⟨i,l,t,f⟩ := ih (by omega)
    refine ⟨i,by omega,t,?_⟩
    intro j a v
    by_cases z : j=n+1
    · rw [z];omega
    exact f _ a (by omega)

def left (q : Label m) (s : State m) := s.pc=q ∧ s.y=0

def right (r : Label m) (s : State m) := s.pc=r ∧ s.x=0

theorem both (a : Rate p q 1) (c : Rate (swapped p) r 1)
    (x : mass s<mass (step p s)) (y : mass s<mass (step p (step p s)))
    (l : ¬stopped p (step p s)) : left q s ∨ right r s := by
  cases g : p s.pc with
  | incX j =>
    have v := a.1 _ j g (by simpa [stopped,step,g] using l)
    obtain ⟨i,z,u,w⟩ := a.loop
    rw [v,u] at g
    cases Instr.incX.inj g
    refine Or.inl ⟨v,?_⟩
    by_cases f : s.y=0
    · exact f
    simp [step,mass,v,u,w,f] at y
    omega
  | incY j =>
    have v := c.only g (by simpa [stopped,step,g] using l)
    obtain ⟨i,z,u,w⟩ := c.reverse
    rw [v,u] at g
    cases Instr.incY.inj g
    refine Or.inr ⟨v,?_⟩
    by_cases f : s.x=0
    · exact f
    simp [step,mass,v,u,w,f] at y
    omega
  | _ => simp [step,mass,g] at x <;> split at x <;> simp at x <;> omega

theorem sample (a : Rate p q 1) (c : Rate (swapped p) r 1)
    (u : First.atStep p s h) (v : n≤h) (g : mass s≤k)
    (f : k+2≤mass (stateAt p s n)) :
    ∃ i, event p s n i k ∧ i<h ∧ (left q (stateAt p s i) ∨ right r (stateAt p s i)) := by
  obtain ⟨i,w⟩ := cross p s g (n:=n) (by omega)
  have b : i+1<n := by
    have e := w.1
    have z := w.2.1
    by_cases t : i=n
    · rw [t] at z;omega
    by_cases r : i+1=n
    · have d := unit p (stateAt p s i)
      rw [←Height.last,r] at d
      omega
    omega
  refine ⟨i,w,by omega,both a c ?_ ?_ ?_⟩
  · rw [←Height.last,w.2.1]
    exact w.2.2 _ (by omega) (by omega)
  · rw [←Height.last,←Height.last,w.2.1]
    exact w.2.2 _ (by omega) (by omega)
  rw [←Height.last]
  exact u.2 _ (by omega)

theorem separate {l : Nat} (a : Rate p q 1) (c : Rate (swapped p) r 1)
    (u : First.atStep p s h) (w : 0<k) (v : k<l)
    (x : event p s n i k) (y : event p s n j l) (t : j<h) :
    ¬(left q (stateAt p s i) ∧ left q (stateAt p s j)) ∧
    ¬(right r (stateAt p s i) ∧ right r (stateAt p s j)) := by
  constructor
  · rintro ⟨z,d⟩
    exact event.shrink a c u w v x y t z.2 d.2 (z.1.trans d.1.symm)
  rintro ⟨z,d⟩
  have a' : Rate (swapped (swapped p)) q 1 := by rw [involution];exact a
  apply event.shrink c a' (Height.mirror u) w v x.flip y.flip t
  · rw [Route.swapped_run];exact z.2
  · rw [Route.swapped_run];exact d.2
  rw [Route.swapped_run,Route.swapped_run]
  exact z.1.trans d.1.symm

theorem ceiling (a : Rate p q 1) (c : Rate (swapped p) r 1)
    (u : First.atStep p s h) (v : n≤h) : mass (stateAt p s n)≤mass s+4 := by
  apply Nat.le_of_not_gt
  intro l
  obtain ⟨i,e,_,b⟩ := sample a c u v (k:=mass s+1) (by omega) (by omega)
  obtain ⟨j,f,y,d⟩ := sample a c u v (k:=mass s+2) (by omega) (by omega)
  obtain ⟨k,g,z,t⟩ := sample a c u v (k:=mass s+3) (by omega) (by omega)
  have x1 := separate a c u (by omega) (by omega) e f y
  have x2 := separate a c u (by omega) (by omega) e g z
  have x3 := separate a c u (by omega) (by omega) f g z
  rcases b with b|b
  · exact x3.2 ⟨d.resolve_left (fun h => x1.1 ⟨b,h⟩),t.resolve_left (fun h => x2.1 ⟨b,h⟩)⟩
  exact x3.1 ⟨d.resolve_right (fun h => x1.2 ⟨b,h⟩),t.resolve_right (fun h => x2.2 ⟨b,h⟩)⟩

end Rule30.Two.Column.Path.Transfer
