import Rule30.WatchHeadCanalDualSource

/-! The same clock phase gives both positive timings and a negative
companion. Search on the bare reference tap, once per length. -/
namespace Rule30.Cable.Dual

def good (f : Nat → Bool) (k : Nat) :=
  f (k+8) && f (k+9) && !(f k && f (k+1))

def search (g : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if g (n+1) then n+1 else search g n

theorem found {g : Nat → Bool} {k n : Nat} (a : k≤n) (b : g k=true) :
    g (search g n)=true := by
  induction n with
  | zero => rw [search,←show k=0 by omega];exact b
  | succ n ih =>
    rw [search]
    split
    · assumption
    rename_i h
    exact ih (by by_cases l : k=n+1;subst k;contradiction;omega)

theorem bounded (g : Nat → Bool) (n : Nat) : search g n≤n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => rw [search];split <;> omega

variable {f : Nat → Bool} {R : Nat} (a : ∀k,f (k+8*R)=(!f k))

include a in
private theorem equalNeighbors :
    ∃i<8*R,f i=f (i+1) := by
  apply Classical.byContradiction
  intro e
  have b (k : Nat) (l : k<8*R) : f (k+1)=(!f k) :=
    Bool.eq_not_of_ne (fun p => e ⟨k,l,p.symm⟩)
  have same (j : Nat) (h : j≤4*R) : f (2*j)=f 0 := by
    induction j with
    | zero => rfl
    | succ i ih =>
      rw [show 2*(i+1)=2*i+1+1 by omega,b _ (by omega),b _ (by omega),Bool.not_not,ih (by omega)]
  have v := same (4*R) (Nat.le_refl _)
  rw [show 2*(4*R)=0+8*R by omega,a] at v
  cases h : f 0 <;> rw [h] at v <;> cases v

include a in
private theorem adjacentLow :
    ∃i<16*R,f i=false ∧ f (i+1)=false := by
  obtain ⟨i,l,c⟩ := equalNeighbors a
  cases h : f i
  · exact ⟨i,by omega,h,c.symm.trans h⟩
  refine ⟨i+8*R,by omega,by rw [a,h];rfl,?_⟩
  rw [show i+8*R+1=i+1+8*R by omega,a,←c,h];rfl

private theorem stepUp (f : Nat → Bool) (i : Nat) (l : f i=false)
    (n : Nat) (b : f (i+8*n)=true) (c : f (i+8*n+1)=true) :
    ∃ k≤i+8*n,good f k=true := by
  induction n with
  | zero => simp [l] at b
  | succ n ih =>
    rw [show i+8*(n+1)=i+8*n+8 by omega] at b c
    cases h : f (i+8*n) <;> cases j : f (i+8*n+1)
    · exact ⟨i+8*n,by omega,by simp [good,h,j,b,c,show i+8*n+9=i+8*n+8+1 by omega]⟩
    · exact ⟨i+8*n,by omega,by simp [good,h,j,b,c,show i+8*n+9=i+8*n+8+1 by omega]⟩
    · exact ⟨i+8*n,by omega,by simp [good,h,j,b,c,show i+8*n+9=i+8*n+8+1 by omega]⟩
    obtain ⟨k,w,e⟩ := ih h j
    exact ⟨k,by omega,e⟩

include a in
theorem choose : good f (search (good f) (24*R))=true := by
  obtain ⟨i,h,l,m⟩ := adjacentLow a
  obtain ⟨k,g,q⟩ := stepUp f i l R (by rw [a,l];rfl)
    (by rw [show i+8*R+1=i+1+8*R by omega,a,m];rfl)
  exact found (by omega : k≤24*R) q

end Rule30.Cable.Dual
