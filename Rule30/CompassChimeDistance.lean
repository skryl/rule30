import Rule30.CompassChimeCompare

/-!
The number of protected commands between the edited result and
its later consumption is unbounded on every installed orbit.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Chime
open Turn (near top)
open Gray (index)
open Ruler (frame)

theorem shallow {j n k : Nat} (d : 2^j ∣ n) (a : n≤k) (b : k<n+2^j-1) :
    index k<j := by
  by_cases z : j≤index k
  · have e := Nat.dvd_sub ((Gray.reached k j).mpr z) d
    have := Nat.le_of_dvd (show 0<k+1-n by omega) e
    omega
  omega

theorem grow {j n k : Nat} (d : 2^j ∣ n) (a : n≤k) (b : k<n+2^j-1) :
    Turn.step k-n+1≤4*(k-n+1) := by
  have u := shallow d a b
  have h := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_of_lt u)) d
  have e := (Gray.reached _ _).mpr (Nat.le_refl (index k))
  have v := Nat.le_of_dvd (show 0<k+1-n by omega) (Nat.dvd_sub e h)
  rw [Turn.step,Turn.trial,Nat.pow_succ]
  cases Turn.branch k (index k) <;> simp <;> omega

theorem depthBound {j n m : Nat} (d : 2^j ∣ n) (h : label n m=n+2^j-1) :
    j≤2*m := by
  have f (k : Nat) (p : k≤m) : label n k-n+1≤4^k := by
    induction k with
    | zero => rw [zero,Nat.sub_self];exact Nat.le_refl _
    | succ k ih =>
      rw [succ,Nat.pow_succ']
      have b : label n k<n+2^j-1 := Nat.lt_of_lt_of_eq (higher _ p) h
      have a : n≤label n k := Nat.le_trans (Nat.le_add_right _ _) (Turn.increase _ _)
      exact Nat.le_trans (grow d a b) (Nat.mul_le_mul_left _ (ih (by omega)))
  have t := f m (Nat.le_refl _)
  rw [h] at t
  have r := Nat.two_pow_pos j
  have u : 2^j≤2^(2*m) := by rw [Nat.pow_mul];change _≤4^m;omega
  by_cases p : j≤2*m
  · exact p
  have e := Nat.le_of_dvd r (Nat.pow_dvd_pow 2 (show 2*m+1≤j by omega))
  have g := Nat.two_pow_pos (2*m)
  rw [Nat.pow_succ] at e
  omega

theorem length {j m : Nat} (h : label (Turn.step (near j)) m=top (j+4)) :
    j≤2*m := by
  apply depthBound (n:=Turn.step (near j))
  · rw [(Turn.close j).2.2.1,Nat.mul_comm];exact Nat.dvd_mul_right ..
  rw [h,(Turn.close j).2.2.1,top,Nat.pow_add];omega

namespace Panel
variable (q : Panel)

theorem remote (n limit : Nat) :
    ∃ j r m d, limit<j ∧ limit<m ∧ limit<q.elapsed n r ∧
      label n r=near j ∧
      let a := Turn.step (near j)
      label a m=top (j+4) ∧ 0<d ∧ q.elapsed a m+8*d<q.elapsed a (m+1) ∧
        (∀ i≤m, ∀ t, q.returns (q.edited j) i t ↔ q.returns (q.row a) i t) ∧
        ∀ t, q.returns (q.edited j) (m+1) t ↔ t=q.elapsed a m+d := by
  obtain ⟨j,h,a,b,c,_⟩ := Turn.both n (n+2*limit+1)
  obtain ⟨r,p⟩ := (a.thenHit b).thenHit c
  obtain ⟨m,d,u,g⟩ := q.witness j
  have w := length u
  have k : j<2^j := Nat.lt_two_pow_self
  have v : label n r=near j := p
  refine ⟨j,r,m,d,by omega,by omega,?_,v,u,g⟩
  rw [elapsed,v]
  have s := monotone (show n≤near j by unfold near;omega)
  have f := Nat.le_mul_of_pos_left (phase (near j)-phase n) (q.e.positive q.i)
  change _≤q.P*(phase (near j)-phase n) at f
  have z : n+limit<near j := by unfold near;omega
  omega

end Panel
end Rule30.Rotor.Front.Pair.Compass.Chime
