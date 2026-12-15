import Rule30.ForwardLocal

/-!
The moving end marker keeps observing the *same* pair until a
write calls for a new location. Its local zero-run test fires
repeatedly. The first interval from contact is one unit and
subsequent intervals are two units each.
-/
namespace Rule30.ForwardEdge
open Rotor.Front.Pair.Compass
open Queue (Panel panel)
open CTS (Program)
open ForwardTandem (blank clear)

theorem blank_iff (p : Program) (j t : Nat) :
    blank ((panel p).stream t) ((panel p).tap j)=true ↔ 2^(j+1)∣t := by
  let q := panel p
  have e : q.source= -2 := rfl
  have s : q.tap j< -2 := by have := q.geometry j;omega
  rw [clear]
  constructor
  · intro h
    have d : 2^j∣t := by
      apply ((q.reset ..).mp)
      apply ((q.blank ..).mpr)
      have u := ((q.blank ..).mp ((q.reset t 0).mpr (by simp))).1
      exact ⟨u,fun i a b => h i (Int.le_of_lt a) (by omega)⟩
    obtain ⟨k,rfl⟩ := d
    have u := h _ (Int.le_refl _) s
    rw [q.active] at u
    have a : k%2≠1 := by
      intro b
      rw [decide_eq_true b] at u
      contradiction
    exact ⟨k/2,by rw [Nat.pow_succ,Nat.mul_assoc,show 2*(k/2)=k by omega]⟩
  rintro ⟨m,rfl⟩ i a b
  change q.tap j≤i at a
  rw [Nat.pow_succ,Nat.mul_assoc]
  by_cases f : i=q.tap j
  · rw [f,q.active,decide_eq_false (by omega)]
  have u := (q.reset (2^j*(2*m)) j).mpr (Nat.dvd_mul_right ..)
  exact ((q.blank ..).mp u).2 _ (by omega) (by omega)

theorem intervals {j T : Nat} (f : ForwardBounce.AtLevel T j) (t : Nat) :
    2^(j+1)∣T+t ↔ ∃ n : Nat, t=(2*n+1)*2^j := by
  obtain ⟨m,rfl⟩ := f
  rw [Nat.pow_succ]
  constructor
  · rintro ⟨k,v⟩
    rw [Nat.mul_assoc] at v
    have l : 2*m+1≤2*k := Nat.le_of_mul_le_mul_left
      (by rw [←v];omega) (Nat.two_pow_pos j)
    refine ⟨k-m-1,?_⟩
    apply Nat.add_left_cancel (n:=2^j*(2*m+1))
    rw [v,Nat.mul_comm (2*(k-m-1)+1),←Nat.mul_add]
    congr 1
    omega
  rintro ⟨n,rfl⟩
  refine ⟨m+n+1,?_⟩
  rw [Nat.mul_comm (2*n+1),←Nat.mul_add,Nat.mul_assoc]
  congr 1
  omega

end Rule30.ForwardEdge
