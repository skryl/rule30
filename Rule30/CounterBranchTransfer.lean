import Rule30.CounterBranchBank

/-!
A reference segment can certify the next digit even for a
completely arbitrary suffix. Each nonzero intermediate trace
forces one further ray into agreement. At the final zero trace,
both phases of the storage bit are possible, at the same address.
-/
namespace Rule30.CounterBranch
open Carrier (ray Agree)
open Transit.Wake

variable {x y : Row} {p n : Nat} {i j : Int}

theorem sync (a : Agree i x y) (b : ray x n i=true) :
    Agree (i+1) (ray x (n+1)) (ray y (n+1)) := by
  intro k l
  by_cases h : k≤i
  · exact a.after _ k h
  rw [show k=i+1 by omega,Carrier.advance,Carrier.advance,Int.add_sub_cancel,
    ← a.after n _ (by omega : i+1-2≤i),← a.after n _ (Int.le_refl i),b]
  simp [localRule]

theorem reproduce (h : Rail x p j) (a : Agree (j-1) x y) : Rail y p j := by
  have diff (n : Nat) : (ray x n j ^^ ray y n j)=(x j ^^ y j) := by
    induction n with
    | zero => rw [start,start]
    | succ n ih =>
      rw [Carrier.advance,Carrier.advance,←a.after n _ (by omega : j-2≤j-1),
        ←a.after n _ (Int.le_refl _),h.guard]
      exact (show ∀ a b c, (localRule a false b ^^ localRule a false c)=(b ^^ c)
        by decide) _ _ _ |>.trans ih
  refine ⟨⟨fun k l => (a.after p k l).symm.trans ((h.before _ l).trans (a k l)),?_⟩,
    fun t => (a.after t _ (Int.le_refl _)).symm.trans (h.guard t)⟩
  intro eq
  have d := diff p
  rw [eq,Bool.xor_left_inj] at d
  exact h.mismatch d

/-- A known prefix ends at i. All following positions up to j−1
are forced, while j itself can remember a bit. -/
structure Path (x : Row) (p : Nat) (i j : Int) : Prop where
  rail : Rail x p j
  lt : i<j
  pass : ∀ k : Int, i≤k → k<j-1 → ∃ t : Nat, t<p ∧ ray x t k=true

theorem Path.copies (h : Path x p i j) (a : Agree i x y) (n : Nat)
    (l : i+n≤j-1) : Agree (i+n) (ray x (p*n)) (ray y (p*n)) := by
  induction n with
  | zero => simpa only [Nat.mul_zero,start,Int.natCast_zero,Int.add_zero]
  | succ n ih =>
    have m : i+n<j-1 := by omega
    obtain ⟨t,g,u⟩ := h.pass (i+n) (by omega) m
    have r : ray (ray x (p*n)) t (i+n)=true := by
      rw [←Carrier.add,Nat.add_comm,(h.rail.before.multiple n).repeat _ _ (by omega),u]
    have e := (sync (ih (by omega)) r).after (p-(t+1))
    rwa [←Carrier.add _ (t+1),←Carrier.add _ (t+1),
      Nat.add_sub_of_le (by omega : t+1≤p),←Carrier.add,←Carrier.add,←Nat.mul_succ,
      show i+↑n+1=i+↑(n+1:Nat) by omega] at e

theorem Path.forces (h : Path x p i j) (a : Agree i x y) :
    Rail (ray y (p*(j-1-i).toNat)) p j := by
  have l := h.lt
  have r := h.copies a (j-1-i).toNat (by omega)
  rw [show i+↑(j-1-i).toNat=j-1 by omega] at r
  exact reproduce (h.rail.later _) r

theorem Path.slot (h : Path x p i j) (a : Agree i x y) : Slot y p j :=
  ⟨_,h.forces a⟩

end Rule30.CounterBranch
