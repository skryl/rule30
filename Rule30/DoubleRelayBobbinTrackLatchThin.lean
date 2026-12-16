import Rule30.DoubleRelayBobbinTrackLatchSilence

/-! Thin any two timestamp sequences at identical retained indices.
Force both sequences into constant residue classes. The skipped
indices can grow arbitrarily fast. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Silence
set_option Elab.async false

theorem recurs (m : Nat) (u : Nat → Nat) (b : ∀i,u i<m) :
    ∃z,∀n,∃j,n≤j ∧ u j=z := by
  induction m generalizing u with
  | zero => exact False.elim (Nat.not_lt_zero _ (b 0))
  | succ m ih =>
    by_cases h : ∀n,∃j,n≤j ∧ u j=m
    · exact ⟨m,h⟩
    simp only [Classical.not_forall,not_exists,not_and] at h
    obtain ⟨n,y⟩ := h
    have a (k : Nat) : u (n+k)<m := by
      have g := b (n+k)
      have f := y (n+k) (by omega)
      omega
    obtain ⟨z,t⟩ := ih (fun i => u (n+i)) a
    refine ⟨z,?_⟩
    intro i
    obtain ⟨k,d,e⟩ := t i
    exact ⟨n+k,by omega,e⟩

theorem multiple {x y p : Nat} (h : x%p=y%p) : p ∣ y-x := by
  have a := Nat.mod_add_div x p
  have b := Nat.mod_add_div y p
  rw [show y-x=p*(y/p)-p*(x/p) by omega]
  exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)

theorem thin (f g : Nat → Nat) {p : Nat} (d : 0<p) (n : Nat) (skip : Nat → Nat) :
    ∃r : Nat → Nat,n≤r 0 ∧ ∀i,
      r i+skip i<r (i+1) ∧ p ∣ f (r (i+1))-f (r i) ∧ p ∣ g (r (i+1))-g (r i) := by
  let u (i : Nat) := f i%p+p*(g i%p)
  have small (i : Nat) : u i<p*p := by
    have a := Nat.mul_le_mul_left p (Nat.mod_lt (g i) d)
    rw [Nat.mul_succ] at a
    have b := Nat.mod_lt (f i) d
    unfold u;omega
  obtain ⟨z,h⟩ := recurs (p*p) u small
  let next (i : Nat) := Classical.choose (h i)
  have step (i : Nat) : i≤next i ∧ u (next i)=z := Classical.choose_spec (h i)
  let r : Nat → Nat := Nat.rec (motive:=fun _ => Nat) (next n) (fun i j => next (j+skip i+1))
  have same (i : Nat) : u (r i)=z := by
    cases i
    · exact (step n).2
    · exact (step _).2
  refine ⟨r,(step n).1,?_⟩
  intro i
  have a := (same i).trans (same (i+1)).symm
  have b := congrArg (fun x : Nat => x%p) a
  dsimp only [u] at a b
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_mod,Nat.mod_mod] at b
  have c : g (r i)%p=g (r (i+1))%p := Nat.eq_of_mul_eq_mul_left d (by omega)
  exact ⟨(step _).1,multiple b,multiple c⟩

def Strict (f : Nat → Nat) := ∀i,f i<f (i+1)

theorem grow {f : Nat → Nat} (h : Strict f) (i j : Nat) (l : i≤j) :
    f i+(j-i)≤f j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.lt_of_le_of_lt (ih (by omega)) (h (i+k))

def reset (f r : Nat → Nat) (i : Nat) := f (r i)-f (r 0)

theorem reset_more {f r : Nat → Nat} (a : Strict f) (b : Strict r) (i : Nat) :
    reset f r (i+1)-reset f r i=f (r (i+1))-f (r i) := by
  have q := grow b 0 i (Nat.zero_le _)
  have u := grow a (r 0) (r i) (by omega)
  have v := grow a (r 0) (r (i+1)) (by have := b i;omega)
  rw [reset,reset]
  omega

theorem reset_strict {f r : Nat → Nat} (a : Strict f) (b : Strict r) :
    Strict (reset f r) := by
  intro i
  have h := grow a _ _ (Nat.le_of_lt (b i))
  have := b i
  have := reset_more a b i
  omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Silence
