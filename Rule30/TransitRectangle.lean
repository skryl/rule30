import Rule30.TransitPhysical

/-!
A finite test for finding a complete exterior return which flips one
additional bit. In a long finite row, the final L sites return after
2^L ticks. If the row as a whole has not returned, the rightmost
changed site supplies a flip over a returning exterior. An earlier
visit to the desired prefix transfers the flip to that prefix.
-/
namespace Rule30.Transit

def Flip (n : Nat) (x : X) : Prop :=
  ∃ y t, Near n x y ∧ steps y t = y ∧ (steps (cons false y) t).val 0 = true

def drop (i : Nat) (x : X) : X :=
  ⟨fun j => x.val (i+j), by
    obtain ⟨n,u⟩ := x.property
    exact ⟨n, fun j h => u _ (by omega)⟩⟩

theorem drop_steps (x : X) (i t : Nat) :
    drop i (steps x t) = steps (drop i x) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have step (y : X) : drop i (next y) = next (drop i y) := by
      apply Subtype.ext
      funext j
      simp [drop,next,Nat.add_assoc]
    rw [steps,step,ih,steps]

theorem flip_transfer {y : X} {t : Nat} (period : steps y t = y)
    (c : Bool) (diff : (steps (cons c y) t).val 0 ≠ c) (u : Nat)
    {n : Nat} {x : X} (near : Near n x (steps y u)) : Flip n x := by
  have commute (z : X) : steps (steps z u) t = steps (steps z t) u := by
    rw [← steps_add,← steps_add,Nat.add_comm]
  have p : steps (steps y u) t = steps y u := by rw [commute,period]
  refine ⟨steps y u,t,near,p,?_⟩
  obtain ⟨a,ha⟩ := steps_cons y t
  obtain ⟨b,hb⟩ := steps_cons y u
  obtain ⟨d,hd⟩ := steps_cons (steps y u) t
  have k := commute (cons c y)
  rw [hb,hd,p,ha,period,hb] at k
  have v : ((c ^^ b) ^^ d) = ((c ^^ a) ^^ b) := congrArg (fun z : X => z.val 0) k
  rw [ha] at diff
  change (c ^^ a) ≠ c at diff
  rw [hd]
  change (false ^^ d) = true
  exact (show ∀ a b c d : Bool, ((c ^^ b) ^^ d) = ((c ^^ a) ^^ b) →
    (c ^^ a) ≠ c → (false ^^ d) = true by decide) _ _ _ _ v diff

private theorem firstChange (x : X) (p r : Nat)
    (top : steps (drop r x) p = drop r x) (change : steps x p ≠ x) :
    ∃ i, i < r ∧ steps (drop (i+1) x) p = drop (i+1) x ∧
      (steps x p).val i ≠ x.val i := by
  induction r with
  | zero =>
    have eq : drop 0 x = x := by apply Subtype.ext; funext i; simp [drop]
    rw [eq] at top
    contradiction
  | succ r ih =>
    by_cases h : steps (drop r x) p = drop r x
    · obtain ⟨i,l,u,v⟩ := ih h
      exact ⟨i,by omega,u,v⟩
    refine ⟨r,by omega,top,?_⟩
    intro e
    apply h
    rw [← drop_steps]
    apply Subtype.ext
    funext j
    cases j with
    | zero => exact e
    | succ j =>
      rw [← drop_steps] at top
      have t := congrArg (fun z : X => z.val j) top
      change (steps x p).val (r+1+j) = x.val (r+1+j) at t
      change (steps x p).val (r+(j+1)) = x.val (r+(j+1))
      rwa [show r+(j+1)=r+1+j by omega]

/-- The L sites nearest the right end may be exempt from the
prefix condition. Every offset farther left must see the target. -/
theorem rectangle {L r n : Nat} {x y : X}
    (blank : ∀ i, r+L ≤ i → y.val i = false)
    (change : steps y (2^L) ≠ y)
    (hits : ∀ j, 1 ≤ j → j ≤ r → ∃ t, Near n x (steps (drop j y) t)) : Flip n x := by
  have top := support_period (drop r y) L (fun i hi => blank _ (by omega))
  obtain ⟨i,l,e,q⟩ := firstChange y _ r top change
  obtain ⟨u,v⟩ := hits (i+1) (by omega) (by omega)
  apply flip_transfer e (y.val i) _ u v
  have eq : cons (y.val i) (drop (i+1) y) = drop i y := by
    apply Subtype.ext
    funext j
    cases j with
    | zero => rfl
    | succ j =>
      change y.val (i+1+j) = y.val (i+(j+1))
      rw [show i+1+j=i+(j+1) by omega]
  rw [eq,← drop_steps]
  exact q

/-- A rectangle for each word suffices at every finite width. -/
theorem rectangles_physical
    (h : ∀ n x, ∃ (L r : Nat) (y : X),
      (∀ i, r+L ≤ i → y.val i = false) ∧ steps y (2^L) ≠ y ∧
      ∀ j, 1 ≤ j → j ≤ r → ∃ t, Near n x (steps (drop j y) t)) :
    Physical := by
  apply ReturnFlip.physical
  intro n x
  obtain ⟨L,r,y,a,b,c⟩ := h n x
  exact rectangle a b c

end Rule30.Transit
