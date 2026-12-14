import Rule30.TransitOddFamily

/-!
A separation test for odd returns. Two occurrences separated by
an odd multiple of gcd(k,p) suffice, where k is the stride and p
any spatial period. The strided period itself may be even.
-/
namespace Rule30.Transit.Capacity
open Arithmetic Cuts

theorem forward_gcd (k p : Nat) (pos : 0 < k) :
    ∃ a b, a*k = k.gcd p + b*p := by
  by_cases z : p = 0
  · exact ⟨1,0,by simp [z]⟩
  by_cases h : p < k
  · obtain ⟨a,b,u⟩ := forward_gcd (k-p) p (by omega)
    have g : (k-p).gcd p = k.gcd p := by
      rw [← Nat.gcd_add_self_left, Nat.sub_add_cancel (by omega)]
    refine ⟨a,b+a,?_⟩
    have eq := congrArg (a * ·) (Nat.sub_add_cancel (show p ≤ k by omega))
    dsimp only at eq
    rw [Nat.mul_add,u,g] at eq
    rw [← eq, Nat.add_mul, Nat.add_assoc]
  · obtain ⟨a,b,u⟩ := forward_gcd k (p-k) pos
    have g : k.gcd (p-k) = k.gcd p := by
      rw [← Nat.gcd_add_self_right, Nat.sub_add_cancel (by omega)]
    refine ⟨a+b,b,?_⟩
    have eq := congrArg (b * ·) (Nat.sub_add_cancel (show k ≤ p by omega))
    dsimp only at eq
    rw [Nat.mul_add] at eq
    rw [Nat.add_mul,u,g,Nat.add_assoc,eq]
termination_by k+p
decreasing_by all_goals omega

theorem period_advance {v : Tape} {p : Nat} (per : ∀ i, v (i+p) = v i)
    (i b : Nat) : v (i+b*p) = v i := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.succ_mul, ← Nat.add_assoc,per,ih]

/-- With an odd number of strides one can stay in place or move
by any requested odd multiple of the greatest common divisor. -/
theorem odd_stride {v : Tape} {k p : Nat} (pos : 0 < k) (per : ∀ i, v (i+p) = v i)
    (q : Nat) : ∃ t, (∀ i, v (i+(2*t+1)*k) = v i) ∨
      (∀ i, v (i+(2*t+1)*k) = v (i+(2*q+1)*k.gcd p)) := by
  obtain ⟨a,b,u⟩ := forward_gcd k p pos
  by_cases e : a % 2 = 1
  · have d : a = 2*(a/2)+1 := by omega
    let r := a/2
    refine ⟨2*q*r+q+r, Or.inr ?_⟩
    intro i
    have f : 2*(2*q*r+q+r)+1 = (2*q+1)*a := by
      have f : a = 2*r+1 := d
      rw [f, Nat.add_mul, Nat.one_mul, Nat.mul_add (2*q), Nat.mul_one,
        show 2*q*(2*r) = 2*(2*q*r) by ac_rfl]
      omega
    rw [f,Nat.mul_assoc,u,Nat.mul_add, ← Nat.mul_assoc _ b p, ← Nat.add_assoc,period_advance per]
  · obtain ⟨c,vk⟩ := Nat.gcd_dvd_left k p
    have d : a = 2*(a/2) := by omega
    have h : 2*((a/2)*c)*k = k + (b*c)*p := by
      rw [← Nat.mul_assoc,← d, Nat.mul_right_comm a c k, u, Nat.add_mul,
        Nat.mul_right_comm b p c, ← vk]
    have hp : 0 < a/2*c := by
      by_cases z : a/2*c = 0
      · rw [show a/2*c=0 by omega] at h
        simp at h
        omega
      omega
    refine ⟨a/2*c-1,Or.inl ?_⟩
    intro i
    have d1 : (2*(a/2*c-1)+1)*k = b*c*p := by
      have e : 2*(a/2*c) = (2*(a/2*c-1)+1)+1 := by omega
      rw [e,Nat.add_mul,Nat.one_mul] at h
      omega
    rw [d1,period_advance per]

theorem spaced {v : Tape} {m k p s q : Nat} {x : X}
    (w : Wave v k) (pos : 0 < k) (per : ∀ i, v (i+p) = v i)
    (fst : ∀ i, i < m → x.val i = v (s+i))
    (snd : ∀ i, i < m → x.val i = v (s+i+(2*q+1)*k.gcd p)) :
    ∃ y t, Near m x y ∧ Near m x (steps y (2*t+1)) := by
  obtain ⟨t,r⟩ := odd_stride pos per q
  let N := s+m+2*(2*t+1)
  refine ⟨drop s (cut v N),t,fun i hi => ?_,fun i hi => ?_⟩
  · change x.val i = if s+i < N then v (s+i) else false
    rw [if_pos (by unfold N;omega),fst i hi]
  rw [← drop_steps]
  change x.val i = (steps (cut v N) (2*t+1)).val (s+i)
  rw [w.inside N _ _ (by unfold N;omega)]
  rcases r with h|h
  · rw [h,fst i hi]
  rw [h,snd i hi]

end Rule30.Transit.Capacity
