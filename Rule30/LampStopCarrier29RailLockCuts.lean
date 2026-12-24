import Rule30.LampStopCarrier29RailLockCode

/-! A long decision tree can be checked in small independent parts.
A path of d choices must check all of its side trees, the intermediate
ports and the exact last face. The kernel also checks both child masks
at every split. -/
namespace Rule30.LampStop.Carrier29.RailLock
set_option Elab.async false

def path (k : Nat) (goal : Face) : Nat → Nat → Face → Bool
  | 0,_,s => decide (s=goal)
  | d+1,w,s => !reduced s && wraps s && dead (k+d) (next s (!(w.testBit 0))) &&
      path k goal d (w >>> 1) (next s (w.testBit 0))

theorem fork {n : Nat} {s a b : Face} (g : reduced s=false ∧ next s false=a ∧ next s true=b)
    (l : dead n a=true) (r : dead n b=true) : dead (n+1) s=true := by
  obtain ⟨h,rfl,rfl⟩ := g
  simp [dead,h,l,r]

theorem subtree {n d w : Nat} {s t : Face} (h : path n t d w s=true)
    (e : dead n t=true) : dead (n+d) s=true := by
  induction d generalizing s w with
  | zero =>
    simp [path] at h
    subst t
    exact e
  | succ d ih =>
    simp only [path,Bool.and_eq_true] at h
    have q := ih h.2
    rw [←Nat.add_assoc,dead]
    have j := h.1.2
    rw [h.1.1.1,h.1.1.2]
    cases c : w.testBit 0 <;> rw [c] at q j <;> simp only [Bool.not_true,Bool.not_false] at j <;>
      simp only [Bool.true_and,Bool.not_true,Bool.false_or,j,q]

theorem branch {n w : Nat} {s a b : Face}
    (e : reduced s=false ∧ wraps s=true ∧ next s (!(w.testBit 0))=a ∧ next s (w.testBit 0)=b)
    (l : dead (590+n) a=true) (r : track n (w >>> 1) b=true) :
    track (n+1) w s=true := by
  obtain ⟨h,f,rfl,rfl⟩ := e
  simp only [track,h,f,l,r,Bool.not_false,Bool.and_self]

theorem splice {n d w : Nat} {s t : Face} (h : path (590+n) t d w s=true)
    (e : track n (w >>> d) t=true) : track (n+d) w s=true := by
  induction d generalizing s w with
  | zero =>
    simp [path] at h
    subst t
    simpa using e
  | succ d ih =>
    simp only [path,Bool.and_eq_true] at h
    have q := ih h.2 (by rw [←Nat.shiftRight_add,Nat.add_comm 1];exact e)
    rw [←Nat.add_assoc,track,←Nat.add_assoc 590 n d,h.1.1.1,h.1.1.2,h.1.2,q]
    rfl

end Rule30.LampStop.Carrier29.RailLock
