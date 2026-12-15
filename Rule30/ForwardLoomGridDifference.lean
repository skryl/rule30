import Rule30.ForwardLoomGridLanguage

/-! The first differing binary digit, expressed by moving an even
and an odd multiple of the corresponding power of two. -/
namespace Rule30.ForwardLoom.Grid

def Difference (k a b : Nat) := ∃r s,a+2^k*r=b+2^k*s ∧ r%2=0 ∧ s%2=1

namespace Difference
variable {i j a b c : Nat}

theorem symm (h : Difference i a b) : Difference i b a := by
  obtain ⟨r,s,e,u,v⟩ := h
  exact ⟨s+1,r+1,by rw [Nat.mul_succ,Nat.mul_succ];omega,by omega,by omega⟩

theorem add (h : Difference i a b) (d : Nat) : Difference i (a+d) (b+d) := by
  obtain ⟨r,s,e,u,v⟩ := h
  exact ⟨r,s,by omega,u,v⟩

theorem mul (h : Difference i a b) {d : Nat} (g : d%2=1) : Difference i (d*a) (d*b) := by
  obtain ⟨r,s,e,u,v⟩ := h
  refine ⟨d*r,d*s,?_,by rw [Nat.mul_mod,g,u],by rw [Nat.mul_mod,g,v]⟩
  rw [Nat.mul_left_comm (2^i),Nat.mul_left_comm (2^i),←Nat.mul_add,←Nat.mul_add,e]

theorem thenHigher (h : Difference i a b) (g : Difference j b c) (l : i<j) : Difference i a c := by
  obtain ⟨r,s,e,u,v⟩ := h
  obtain ⟨p,q,f,_,_⟩ := g
  obtain ⟨m,w⟩ := Nat.pow_dvd_pow 2 l
  rw [w,Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at f
  exact ⟨r+2*(m*p),s+2*(m*q),by rw [Nat.mul_add,Nat.mul_add (2^i) s];omega,
    by omega,by omega⟩

theorem chain (h : Difference i a b) (g : Difference j b c) (l : i≠j) :
    Difference (min i j) a c := by
  rcases Nat.lt_or_gt_of_ne l with m|m
  · rw [Nat.min_eq_left (by omega)];exact h.thenHigher g m
  rw [Nat.min_eq_right (by omega)];exact (g.symm.thenHigher h.symm m).symm

theorem mod16 (h : Difference i a b) (l : 4≤i) : a%16=b%16 := by
  obtain ⟨r,s,e,_,_⟩ := h
  obtain ⟨m,w⟩ := Nat.pow_dvd_pow 2 l
  rw [w,Nat.mul_assoc,Nat.mul_assoc (2^4),show 2^4=16 from rfl] at e
  omega

theorem odd (h : Difference i a b) (l : 2^(i+1)∣b) : ∃u,a=2^i*u ∧ u%2=1 := by
  obtain ⟨r,s,e,p,q⟩ := h
  obtain ⟨k,rfl⟩ := l
  rw [Nat.pow_succ,Nat.mul_assoc,←Nat.mul_add] at e
  have g : r≤2*k+s := Nat.le_of_mul_le_mul_left (by omega) (Nat.two_pow_pos i)
  exact ⟨2*k+s-r,by rw [Nat.mul_sub];omega,by omega⟩

end Difference
end Rule30.ForwardLoom.Grid
