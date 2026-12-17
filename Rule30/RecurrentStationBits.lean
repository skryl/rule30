import Rule30.RecurrentStationPair

/-!
Every ordinary column takes both bit values infinitely often. In
particular, no one-bit test can stay silent on even one input here.
-/
namespace Rule30.Recurrent.Station
open Routing.Op

variable {x : Row} {s : Int} {T : Nat}

def Fixed (x : Row) (s : Int) (T : Nat) (b : Bool) :=
  ∀ n ≥ T, run x n s = b

theorem Fixed.periodic {b : Bool} (p : Fixed x s T b) : Periodic x s :=
  ⟨T,1,by decide,fun n h => (p _ (by omega)).trans (p _ h).symm⟩

theorem low (h : LeftEq x ground) (p : Fixed x s T false) : False := by
  have q : Periodic x (s+1) := by
    by_cases f : ∃ n ≥ T, run x n (s+1) = true
    · obtain ⟨n,u,v⟩ := f
      have g (k : Nat) : run x (n+k) (s+1)=true := by
        induction k with
        | zero => exact v
        | succ k ih =>
          rw [←Nat.add_assoc,run,step,Int.add_sub_cancel,p _ (by omega),ih]
          rfl
      apply Fixed.periodic (T:=n) (b:=true)
      intro j hj
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
      exact g k
    apply Fixed.periodic (T:=T) (b:=false)
    intro n hn
    cases c : run x n (s+1) with
    | false => rfl
    | true => exact False.elim (f ⟨n,hn,c⟩)
  have := unique h p.periodic q
  omega

theorem high (h : LeftEq x ground) (p : Fixed x s T true) : False := by
  apply low (s:=s-1) (T:=T) h
  intro n hn
  have g := p (n+1) (by omega)
  rw [run,step,p n hn] at g
  cases c : run x n (s-1)
  · rfl
  simp [c,localRule] at g

theorem both (h : LeftEq x ground) (s : Int) (T : Nat) (b : Bool) :
    ∃ n ≥ T, run x n s=b := by
  apply Classical.byContradiction
  intro g
  have t : Fixed x s T (!b) := by
    intro n hn
    have f : run x n s≠b := fun q => g ⟨_,hn,q⟩
    cases b <;> cases c : run x n s <;> simp_all
  cases b
  · exact high h t
  exact low h t

/-- When the eastern cell falls, the preceding pair had to be 11. -/
theorem ones (h : LeftEq x ground) (s : Int) (T : Nat) :
    ∃ n ≥ T, run x n s=true ∧ run x n (s+1)=true ∧ run x (n+1) (s+1)=false := by
  obtain ⟨n,hn,u⟩ := both h (s+1) T true
  apply Classical.byContradiction
  intro f
  have g (k : Nat) : run x (n+k) (s+1)=true := by
    induction k with
    | zero => exact u
    | succ k ih =>
      rw [←Nat.add_assoc]
      cases p : run x (n+k) s
      · rw [run,step,Int.add_sub_cancel,p,ih];rfl
      cases v : run x (n+k+1) (s+1)
      · exact False.elim (f ⟨n+k,by omega,p,ih,v⟩)
      rfl
  apply high (T:=n) (s:=s+1) h
  intro j hj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  exact g k

end Rule30.Recurrent.Station
