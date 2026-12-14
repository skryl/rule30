import Rule30.WatchDescent

/-!
Two local inequalities imply a uniform first-report deadline.

The first bounds how many old period blocks can ever be consumed.
The second counts a pass whenever there is no period block at the
front. When the front is shielded, look one block deeper. On any
trajectory which reports, this recursion has bounded depth.

This file proves the implication. It does not assume or construct
a solution of either inequality.
-/
namespace Rule30.Watched.Control.Edge.Descent

def Reaches (x : Nat) := alarm.eventually (seed (0,x))

theorem remove {x : Nat} (h : Reaches (block x)) : Reaches x := by
  change alarm.eventually (seed (1,x)) at h
  obtain ⟨t,ht⟩ := (reports _ _).mp h
  exact (reports x 0).mpr ⟨t,by omega⟩

theorem gap {x : Nat} (e : x.testBit 0=false) :
    Gap (seed (0,x)) 4 (seed (0,pass x)) := by
  have h := one (x:=x) (n:=0) (by simp [cost,e])
  simpa [cost,drift,e] using h

def fee (x : Nat) := if x%128=50 then 0 else 1

structure Budget (m : Nat) where
  rank : Nat → Nat
  bound : ∀ x, rank x ≤ m
  check : ∀ x, cost x + rank (drift x) ≤ rank x

structure Pace (n : Nat) where
  rank : Nat → Nat
  bound : ∀ x, rank x ≤ n
  stop : ∀ x, x.testBit 0=true → 0<rank x
  check : ∀ x, x.testBit 0=false → 0<rank (pass x) →
    fee x + rank (pass x) ≤ rank x

variable {x t m n : Nat}

theorem Budget.shallow (b : Budget m) (h : Reaches x) :
    ∀ z, x ≠ packed m z := by
  rintro z rfl
  exact silent b.rank b.check (b.bound z) h

namespace Pace
variable (p : Pace n)

theorem positive (h : Reaches x) : 0<p.rank x := by
  obtain ⟨t,fired⟩ := h
  induction t using Nat.strongRecOn generalizing x with
  | ind t ih =>
    cases e : x.testBit 0 with
    | true => exact p.stop _ e
    | false =>
      have g := gap e
      have le : 4≤t := Nat.le_of_not_lt fun lt => g.silent _ lt fired
      have k := ih (t-4) (by omega) (x:=pass x) (by
        rw [←g.eq,←run_add,Nat.add_sub_of_le le]
        exact fired)
      have := p.check x e k
      omega

def value (p : Pace n) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, x => (n+1)^k*p.rank x + if x%128=50 then p.value k (x/128) else 0

theorem lt (k x : Nat) : p.value k x < (n+1)^k := by
  induction k generalizing x with
  | zero => simp [value]
  | succ k ih =>
    have a := Nat.mul_le_mul_left ((n+1)^k) (p.bound x)
    have b := ih (x/128)
    rw [value,Nat.pow_succ,Nat.mul_succ]
    split <;> omega

theorem at_block (k x : Nat) :
    p.value (k+1) (block x)=(n+1)^k*p.rank (block x)+p.value k x := by
  rw [value,if_pos (show block x%128=50 by unfold block;omega),
    show block x/128=x by unfold block;omega]

theorem nonzero (k : Nat) (h : Reaches x) : 0<p.value (k+1) x := by
  rw [value]
  exact Nat.add_pos_left (Nat.mul_pos (Nat.pow_pos (by omega)) (p.positive h)) _

theorem decrease (k : Nat) (few : ∀ z, x≠packed k z) (h : Reaches x)
    (e : x.testBit 0=false) : p.value k (pass x)<p.value k x := by
  induction k generalizing x with
  | zero => exact False.elim (few x rfl)
  | succ k ih =>
    have h' : Reaches (pass x) := (gap e).eventual.mp h
    have budget := p.check _ e (p.positive h')
    by_cases yes : x%128=50
    · obtain ⟨z,rfl⟩ : ∃ z, x=block z := ⟨x/128,by unfold block;omega⟩
      have short : ∀ a, z≠packed k a := by
        rintro a rfl
        exact few a rfl
      have above := Nat.mul_le_mul_left ((n+1)^k)
        (show p.rank (pass (block z))≤p.rank (block z) by omega)
      rw [p.at_block]
      cases q : z.testBit 0 with
      | false =>
        have d := ih short (remove h) q
        rw [shielding q,p.at_block]
        rw [shielding q] at above
        omega
      | true =>
        have r := marker z
        rw [q] at r
        change pass (block z)%128=90 at r
        rw [value,if_neg (by omega)]
        have pos : 0<p.value k z := by
          cases k with
          | zero => exact False.elim (short z rfl)
          | succ k => exact p.nonzero k (remove h)
        omega
    · have above := Nat.mul_le_mul_left ((n+1)^k)
        (show p.rank (pass x)+1≤p.rank x by
          rw [fee,if_neg yes] at budget
          omega)
      have less := p.lt k (pass x/128)
      rw [Nat.mul_succ] at above
      rw [value,value,if_neg yes]
      split <;> omega

theorem first_bound (b : Budget m) (h : Reaches x) :
    ∃ s, First (seed (0,x)) (4*s) ∧ s<p.value m x := by
  suffices aux : ∀ a y, p.value m y=a → Reaches y →
      ∃ s, First (seed (0,y)) (4*s) ∧ s<a from aux _ _ rfl h
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    rintro y rfl r
    cases e : y.testBit 0 with
    | true =>
      refine ⟨0,(first y 0 _).mpr ⟨0,rfl,rfl,e⟩,?_⟩
      cases m with
      | zero => exact False.elim (b.shallow r y rfl)
      | succ m => exact p.nonzero m r
    | false =>
      have g := gap e
      have d := p.decrease m (b.shallow r) r e
      obtain ⟨s,f,small⟩ := ih _ d _ rfl (g.eventual.mp r)
      refine ⟨s+1,?_,by omega⟩
      rw [show 4*(s+1)=4+4*s by omega]
      exact g.completes f

theorem deadline (b : Budget m) (p : Pace n) (x : Nat) :
    alarm.eventually (state 0 x) ↔
    ∃ t<4*(n+1)^m, alarm.fires (run (state 0 x) t) := by
  constructor
  · intro h
    obtain ⟨s,f,small⟩ := p.first_bound (x:=x) b h
    exact ⟨4*s,by have := p.lt m x; omega,f.1⟩
  rintro ⟨t,_,hit⟩
  exact ⟨t,hit⟩

end Pace
end Rule30.Watched.Control.Edge.Descent
