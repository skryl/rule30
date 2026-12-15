import Rule30.WatchHeadCanalCompareApex

/-! On a non-reporting input, one lock is permanent. The
eleven cells of its protected set can never recreate a fresh
period at the same station. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare

private theorem locks {x : Row} {b : Int} {z d : Nat}
    (p : inspect sleeps d 0 z=true) (h : Agree (lay b 0 z) x (b+533))
    (l : d+11≤533) : Locked (run x d) b d := by
  obtain ⟨v,w,e,r⟩ := inspected p b
  rw [Nat.zero_add] at e r
  rw [sleeps,decide_eq_true_eq] at e
  have g := v.2
  rw [Nat.zero_add] at g
  refine ⟨(h.after d).lower g (by omega),w%2^11,e,?_⟩
  intro i hi
  rw [←h.after d _ (by omega),r,upper,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]

private theorem preserve {x : Row} {b : Int} {j d : Nat}
    (l : j≤d) (h : Locked (run x j) b j) : Locked (run x d) b d := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction n with
  | zero => exact h
  | succ n ih => exact ih.step.2


set_option maxRecDepth 5000 in
theorem stopped {m n d : Nat} (p : m≤n) (l : 260≤d) :
    Locked (run (board .gt m n) d) (origin m) d := by
  have q := earliest .gt m n
  rw [show min m n=m by omega] at q
  rcases Nat.lt_or_eq_of_le p with g|rfl
  · rw [which,if_pos g] at q
    exact preserve (j:=234) (by omega) (locks (by decide +kernel) q (by decide))
  rw [which,if_neg (by omega),if_neg (by omega)] at q
  exact preserve (j:=260) l (locks (by decide +kernel) q (by decide))

private def pick : Nat → Nat → Nat
  | 0,_ => 0
  | i+1,z => if slab.testBit i=z.testBit i then pick i z else i

private def witness := pick 11

set_option maxRecDepth 4096 in
private theorem mismatch : ∀ t : Fin 13, ∀ z∈safe t.val,
    witness z<11 ∧ slab.testBit (witness z)≠z.testBit (witness z) := by decide +kernel


theorem virgin (m n k d : Nat) : ¬Locked (board .gt m n) (origin k) d := by
  rintro ⟨_,z,h,e⟩
  obtain ⟨l,p⟩ := mismatch ⟨d%13,by omega⟩ z h
  have g := e (witness z) l
  rw [literal,if_neg,base] at g
  · rw [show ((origin k+1+↑(witness z)-1)%533).toNat=witness z by unfold origin;omega] at g
    exact p g.symm
  change ¬(_=origin m+55 ∨ _=origin n+61)
  unfold origin
  omega

theorem darkAge {m n r s d : Nat} (p : m≤n) (q : r≤s)
    (e : run (board .gt m n) d=board .gt r s) : d=0 := by
  rcases jump p q e with h|h
  · exact h
  have u := stopped p (show 260≤d by omega)
  rw [e] at u
  exact (virgin r s m d u).elim

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare
