import Rule30.TrackBeaconParse

/-! A bounded deterministic sequence is eventually periodic.
The statement keeps both the cutoff and a usable modulus. -/
namespace Rule30.TrackBeacon.Residue
set_option Elab.async false

def Repeats (f : Nat → Nat) :=
  ∃a p,0<p ∧ ∀x y,a≤x → a≤y → x%p=y%p → f x=f y

theorem collision (b : Nat) (f : Nat → Nat) (h : ∀x,f x<b) : ∃i j,i<j ∧ f i=f j := by
  induction b generalizing f with
  | zero => have := h 0;omega
  | succ b ih =>
    by_cases e : ∃i,f i=b
    · obtain ⟨i,g⟩ := e
      by_cases c : ∃j,i<j ∧ f j=b
      · obtain ⟨j,l,q⟩ := c
        exact ⟨i,j,l,g.trans q.symm⟩
      have d (x : Nat) : f (i+1+x)<b := by
        have := h (i+1+x)
        by_cases p : f (i+1+x)=b
        · exact False.elim (c ⟨_,by omega,p⟩)
        omega
      obtain ⟨x,y,u,v⟩ := ih _ d
      exact ⟨i+1+x,i+1+y,by omega,v⟩
    exact ih f (fun x => by have := h x;have t : f x≠b := fun z => e ⟨x,z⟩;omega)

theorem offset {x y p : Nat} (h : x≤y) (e : x%p=y%p) : ∃t,y=x+p*t := by
  have a := Nat.mod_add_div x p
  have b := Nat.mod_add_div y p
  rw [e] at a
  exact ⟨y/p-x/p,by rw [Nat.mul_sub];omega⟩

theorem eventual (f : Nat → Nat) (b : Nat) (bound : ∀x,f x<b)
    (step : ∀x y,f x=f y → f (x+1)=f (y+1)) : Repeats f := by
  obtain ⟨a,c,h,e⟩ := collision b f bound
  let p := c-a
  have move (x : Nat) (l : a≤x) : f x=f (x+p) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
    clear l
    induction j with
    | zero => rw [Nat.add_zero,show a+p=c from Nat.add_sub_of_le (by omega)];exact e
    | succ j ih =>
      rw [show a+(j+1)+p=a+j+p+1 by omega]
      exact step _ _ ih
  have same (x y : Nat) (l : a≤x) (g : x≤y) (r : x%p=y%p) : f x=f y := by
    obtain ⟨t,rfl⟩ := offset g r
    clear g r
    induction t with
    | zero => rw [Nat.mul_zero,Nat.add_zero]
    | succ t ih => rw [Nat.mul_succ,←Nat.add_assoc,←move _ (by omega),ih]
  refine ⟨a,p,by unfold p;omega,?_⟩
  intro x y l u z
  rcases Nat.le_total x y with r|r
  · exact same _ _ l r z
  exact (same _ _ u r z.symm).symm

theorem powers (a m : Nat) (h : 0<m) : Repeats (fun n => a^n%m) := by
  apply eventual _ m (fun _ => Nat.mod_lt _ h)
  intro x y e
  dsimp only at e ⊢
  rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_mod,Nat.mul_mod (a^y),e]

theorem twice {f : Nat → Nat} (h : Repeats f) : Repeats (fun k => f (2^k-1)) := by
  obtain ⟨a,p,hp,u⟩ := h
  obtain ⟨b,r,hr,v⟩ := powers 2 p hp
  refine ⟨a+b,r,hr,?_⟩
  intro x y l g z
  have c := Nat.lt_two_pow_self (n:=x)
  have d := Nat.lt_two_pow_self (n:=y)
  apply u _ _ (by omega) (by omega)
  apply cancel (c:=1)
  rw [Nat.add_sub_of_le (by omega),Nat.add_sub_of_le (by omega)]
  exact v x y (by omega) (by omega) z

end Rule30.TrackBeacon.Residue
