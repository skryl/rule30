import Rule30.TwoColumnBlindBound

/-!
On the suffix after the last running Y zero, always take the positive
Y exits. This projects the suffix to a one-counter calculation. Its
length depends on the actual X value after that last visit to zero.
-/
namespace Rule30.Two.Column.Path.Blind
open Reach
open Ray (Table State)
open Height (project)
variable {m : Nat} {p : Table m} {s : State m} {h b : Nat}

def force (p : Table m) : Table m := fun q =>
  match p q with
  | .incY i | .decY i _ => .decY i i
  | op => op

theorem positive (p : Table m) (v : State m) (e : 0<v.y) :
    step (force p) (project v)=project (step p v) := by
  cases g : p v.pc <;> simp [project,step,force,g,Nat.ne_of_gt e] <;> split <;> rfl

theorem agree (p : Table m) (s : State m) (k : Nat)
    (f : ∀ i, i<k → 0<(stateAt p s i).y) :
    stateAt (force p) (project s) k=project (stateAt p s k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Height.last,Height.last p s,ih (fun i e => f i (by omega)),positive _ _ (f k (by omega))]

theorem finish (a : First.atStep p s h) (f : ∀ i, i<h → 0<(stateAt p s i).y) :
    h<(m+1)*(s.x+(m+1)+1) := by
  have v (k : Nat) (l : k≤h) :
      stopped (force p) (stateAt (force p) (project s) k) ↔ stopped p (stateAt p s k) := by
    rw [agree _ _ _ (fun i e => f i (by omega))]
    cases e : p (stateAt p s k).pc <;> simp [stopped,force,project,e]
  have t : First.atStep (force p) (project s) h :=
    ⟨(v _ (by omega)).mpr a.1,fun i l g => a.2 i l ((v i (by omega)).mp g)⟩
  have u : Height.noRaise (force p) := by
    intro q i
    cases g : p q <;> simp [force,g]
  simpa only [Height.credit,project,Nat.mul_zero,Nat.add_zero] using
    Height.clock t (Height.decreasing u _ _)

theorem split (p : Table m) (s : State m) (h : Nat) :
    ∃ k, k≤h ∧ (k=0 ∨ ∃ t, k=t+1 ∧ (stateAt p s t).y=0) ∧
      ∀ i, k≤i → i<h → 0<(stateAt p s i).y := by
  induction h with
  | zero => exact ⟨0,by omega,Or.inl rfl,fun i _ e => by omega⟩
  | succ h ih =>
    by_cases e : (stateAt p s h).y=0
    · exact ⟨h+1,by omega,Or.inr ⟨h,rfl,e⟩,fun i u l => by omega⟩
    obtain ⟨k,v,u,t⟩ := ih
    refine ⟨k,by omega,u,fun i r f => ?_⟩
    by_cases b : i=h
    · rw [b];omega
    exact t i r (by omega)

def stages (m b : Nat) := budget m b + (m+1)*(rangeX m b+(m+1)+1)

theorem clock (d : blind p) (v : covers s b) (a : First.atStep p s h) : h<stages m b := by
  obtain ⟨k,e,r,f⟩ := split p s h
  have u := finish (Height.drop a e) (by
    intro i l
    rw [← Height.add]
    exact f _ (by omega) (by omega))
  have w : k≤budget m b ∧ (stateAt p s k).x≤rangeX m b := by
    rcases r with r|⟨t,r,z⟩
    · subst k
      refine ⟨Nat.zero_le _,?_⟩
      change s.x≤_
      have := v.1
      unfold rangeX
      omega
    subst k
    have t0 := before d a v e z
    have g := (ranges d a v e z (i:=t) (by omega)).1
    have l : (stateAt p s (t+1)).x≤(stateAt p s t).x+1 := by
      rw [Height.last]
      generalize stateAt p s t=c
      cases o : p c.pc <;> simp [step,o] <;> split <;> simp <;> omega
    exact ⟨t0,by omega⟩
  have g := Nat.lt_of_lt_of_le u (Nat.mul_le_mul_left (m+1)
    (Nat.add_le_add_right (Nat.add_le_add_right w.2 (m+1)) 1))
  unfold stages
  omega

end Rule30.Two.Column.Path.Blind
