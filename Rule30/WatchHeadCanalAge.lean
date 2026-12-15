import Rule30.WatchHeadCanalMoves

/-! The timing constraint for the natural Queue clock is rigid.
At the same cumulative strobe count, two command boundaries must
have the same address and the same consumed original prefix. This
holds even for different tables, input lengths and remaining tapes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Age
open Compass.Pulse (Word)

theorem injective {x y : Word} (h : body x=body y) : x=y := by
  induction x generalizing y with
  | nil =>
    cases y
    · rfl
    simp only [body] at h
    omega
  | cons a x ih =>
    cases y with
    | nil => simp only [body] at h;omega
    | cons b y =>
      rw [body,body] at h
      cases a <;> cases b <;> simp [Bool.toNat] at h
      all_goals first | omega | exact congrArg (List.cons _) (ih (by omega))

theorem split (w : Word) (k : Nat) :
    body w=body (w.take k)+2^(3*k)*body (w.drop k) := by
  by_cases h : w.length≤k
  · simp [List.take_of_length_le h,List.drop_eq_nil_of_le h,body]
  have e := Queue.append (w.take k) (w.drop k)
  rwa [List.take_append_drop,List.length_take,Nat.min_eq_left (by omega)] at e

theorem residue (w : Word) (k : Nat) :
    body w%2^(3*k)=body (w.take k) := by
  rw [split w k,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
  exact Nat.lt_of_lt_of_le (bounded _) (Nat.pow_le_pow_right (by decide)
    (by rw [List.length_take];omega))

variable {u k l : Nat} {w x v y : Word}

private theorem compared (h : launch 0 w+u=launch (3*k) v)
    (g : launch 0 x+u=launch (3*l) y) :
    body w+launch (3*l) y=body x+launch (3*k) v := by
  rw [←h,←g,formula,formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul]
  omega

theorem consumed (h : launch 0 w+u=launch (3*k) v)
    (g : launch 0 x+u=launch (3*l) y) (a : k≤l) :
    w.take k=x.take k := by
  obtain ⟨i,hi⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 3*k≤3*l)) (Queue.aligned (3*l) y)
  obtain ⟨j,hj⟩ := Queue.aligned (3*k) v
  have e := congrArg (fun n : Nat => n%2^(3*k)) (compared h g)
  dsimp only at e
  rw [hi,hj,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,residue,residue] at e
  exact injective e

private theorem order (h : launch 0 w+u=launch (3*k) v)
    (g : launch 0 x+u=launch (3*l) y) : l≤k := by
  by_cases m : l≤k
  · exact m
  have a : k≤l := by omega
  obtain ⟨i,hi⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 3*k+1≤3*l)) (Queue.aligned (3*l) y)
  have e := compared h g
  rw [hi,Nat.pow_succ,Nat.mul_assoc,formula,split w k,split x k,consumed h g a,
    Nat.add_assoc,Nat.add_assoc] at e
  have f := Nat.add_left_cancel e
  rw [←Nat.mul_add,←Nat.mul_add] at f
  have z := Nat.mul_left_cancel (Nat.two_pow_pos _) f
  have p := twice (w.drop k)
  have q := twice (x.drop k)
  have r := twice v
  omega

theorem rigid (h : launch 0 w+u=launch (3*k) v)
    (g : launch 0 x+u=launch (3*l) y) :
    k=l ∧ w.take k=x.take k := by
  have a := order h g
  have b := order g h
  exact ⟨by omega,consumed h g b⟩

theorem balance (h : launch 0 w+u=launch (3*k) v)
    (g : launch 0 x+u=launch (3*k) y) :
    body (w.drop k)+body y=body (x.drop k)+body v := by
  have e := compared h g
  rw [formula,formula,split w k,split x k,consumed h g (Nat.le_refl _),
    Nat.add_assoc,Nat.add_assoc] at e
  have f := Nat.add_left_cancel e
  rw [←Nat.mul_add,←Nat.mul_add] at f
  have z := Nat.mul_left_cancel (Nat.two_pow_pos _) f
  omega

theorem generated (h : launch 0 w+u=launch (3*k) v)
    (g : launch 0 x+u=launch (3*l) y) (a : w.length≤k) (b : x.length≤l) :
    k=l ∧ w=x ∧ v=y := by
  obtain ⟨rfl,p⟩ := rigid h g
  rw [List.take_of_length_le a,List.take_of_length_le b] at p
  have e := balance h g
  rw [List.drop_eq_nil_of_le a,List.drop_eq_nil_of_le b] at e
  exact ⟨rfl,p,injective (Nat.add_left_cancel e.symm)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Age
