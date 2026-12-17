import Rule30.RecurrentStation

/-!
No two different stationary columns can both have eventually periodic
output. There is no restriction on the distance between them or on
the two proposed periods.
-/
namespace Rule30.Recurrent.Station
open Routing.Op StationCapacity

variable {x : Row} {s : Int}

def Cycle (x : Row) (s : Int) (T p : Nat) :=
  ∀ n ≥ T, run x (n+p) s = run x n s

def Periodic (x : Row) (s : Int) := ∃ T p, 0 < p ∧ Cycle x s T p

theorem Cycle.repeat {T p : Nat} (h : Cycle x s T p) (n : Nat) (e : T≤n) (k : Nat) :
    run x (n+p*k) s=run x n s := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,h _ (by omega),ih]

theorem Cycle.lock {T p C : Nat} (h : Cycle x s T p) (l : T≤C) (q j H : Nat) :
    EqualAt (run x (13*(C+p*q*j))) (run x (13*C)) s H := by
  intro t _
  rw [←run_add,←run_add,show 13*(C+p*q*j)+t = (13*C+t)+p*(13*q*j) by
    rw [Nat.mul_add,show 13*(p*q*j)=p*(13*q*j) by ac_rfl]; omega]
  exact h.repeat _ (by omega) _

theorem apart (h : LeftEq x ground) (w : Nat) :
    ¬ (Periodic x s ∧ Periodic x (s+↑w+1)) := by
  rintro ⟨⟨a,p,hp,f⟩,⟨b,q,hq,g⟩⟩
  let C := a+b+(-s).toNat
  let k := fun j => C+p*q*j
  let rows := fun j => run x (13*k j)
  let m := 2^w+1
  have locks : ∀ j < m, ∀ H, Clamps (rows j) (rows 0) s w H := by
    intro j _ H
    have e : rows 0 = run x (13*C) := by simp [rows,k]
    rw [e]
    constructor
    · exact f.lock (by unfold C;omega) q _ _
    · unfold rows k
      rw [Nat.mul_comm p q]
      exact g.lock (by unfold C;omega) p _ _
  have d : ∀ i j, i<j → j<m → ∃ t : Nat, ∃ z : Int, z ≤ s+↑w+1 ∧
      run (rows i) t z ≠ run (rows j) t z := by
    intro i j lt _
    have m : k i<k j :=
      Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left lt (Nat.mul_pos hp hq)) _
    obtain ⟨z,_,u,v⟩ := compare h h m
    exact ⟨0,z,by unfold edge k C at u; omega,v⟩
  have lb := unbounded locks d
  have ub := Nat.pow_le_pow_right (by decide : 0<2) (cost (rows 0) (s+↑w+1) w)
  exact Nat.not_succ_le_self _ (Nat.le_trans lb ub)

theorem unique (h : LeftEq x ground) {r : Int}
    (p : Periodic x s) (q : Periodic x r) : s=r := by
  by_cases d : s<r
  · exact False.elim (apart (s:=s) h (r-s-1).toNat
      ⟨p,by rw [show s+↑(r-s-1).toNat+1=r by omega];exact q⟩)
  by_cases b : r<s
  · exact False.elim (apart (s:=r) h (s-r-1).toNat
      ⟨q,by rw [show r+↑(s-r-1).toNat+1=s by omega];exact p⟩)
  omega

end Rule30.Recurrent.Station
