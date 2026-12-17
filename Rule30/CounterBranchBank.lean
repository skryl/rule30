import Rule30.TransitWakeArray

/-!
One protected digit suffices to force arbitrarily many more. No
condition is imposed on the western field, except the period of
the prefix in the hypothesis. In particular it need not be blank.
-/
namespace Rule30.CounterBranch
open Carrier (ray Agree)
open Transit.Wake

variable {x : Row} {p q n t : Nat} {i j : Int}

theorem shorter (h : Rail x p i) (lt : p<q) :
    ¬Closed x q (i+bound q) := by
  intro r
  obtain ⟨a,b,l,u,e⟩ := Cascade.duplicate (bound q) (fun k => code x q (i+k))
    (fun _ => code.small ..)
  have f := (code.same e).before r (by omega) (by omega) b
  have g := (f 0 (by omega)).1
  have k := (f p lt).1
  rw [start,Int.add_sub_cancel] at g
  rw [Int.add_sub_cancel,h.before _ (by omega),g] at k
  exact h.mismatch k.symm

/-- A protected digit and all sufficiently late dates when it is ready. -/
def Slot (x : Row) (p : Nat) (i : Int) := ∃ s, Rail (ray x s) p i

theorem Slot.later (h : Slot x p i) (t : Nat) : Slot (ray x t) p i := by
  obtain ⟨s,g⟩ := h
  exact ⟨s,by rw [← Carrier.add,Nat.add_comm,Carrier.add];exact g.later t⟩

theorem Slot.coexist (h : Slot x p i) (g : Slot x q j) :
    ∃ t, Rail (ray x t) p i ∧ Rail (ray x t) q j := by
  obtain ⟨s,a⟩ := h
  obtain ⟨t,b⟩ := g
  exact ⟨s+t,by rw [Carrier.add];exact a.later _,by rw [Nat.add_comm,Carrier.add];exact b.later _⟩

theorem Slot.unique (h : Slot x p i) (g : Slot x p j) : i=j := by
  obtain ⟨_,a,b⟩ := h.coexist g
  rcases Int.lt_trichotomy i j with l|l|l
  · exact False.elim (a.mismatch (b.before _ (by omega)))
  · exact l
  exact False.elim (b.mismatch (a.before _ (by omega)))

theorem Slot.lt (h : Slot x p i) (g : Slot x (p*2) j) : i<j := by
  obtain ⟨_,a,b⟩ := h.coexist g
  exact Int.lt_of_not_ge (fun l => b.mismatch (a.double _ l))

theorem grow (h : Rail x p i) (pos : 0<p) :
    ∃ j, i<j ∧ j≤i+bound (p*2) ∧ Rail (ray x (cost (p*2))) (p*2) j := by
  let q := p*2
  have r : Closed x q (i-1) := h.double.lower (by omega)
  rcases progress r (by unfold q;omega) (bound q+1) with c|⟨j,lo,hi,a⟩
  · exact False.elim (shorter (h.later _) (by unfold q;omega) (c.lower (by omega)))
  have l := Int.lt_of_not_ge (show ¬j≤i from fun z => a.mismatch (h.double.after _ _ z))
  exact ⟨j,l,by unfold q at *;omega,a⟩

theorem Slot.grow (h : Slot x p i) (pos : 0<p) :
    ∃ j, i<j ∧ j≤i+bound (p*2) ∧ Slot x (p*2) j := by
  obtain ⟨s,e⟩ := h
  obtain ⟨j,l,u,g⟩ := CounterBranch.grow e pos
  exact ⟨j,l,u,s+cost (p*2),by rw [Carrier.add]; exact g⟩

theorem Slot.unbounded (h : Slot x p i) (pos : 0<p) (n : Nat) :
    ∃ j, i+n≤j ∧ Slot x (p*2^n) j := by
  induction n with
  | zero => exact ⟨i,by simp,by simpa⟩
  | succ n ih =>
    obtain ⟨k,l,g⟩ := ih
    obtain ⟨j,u,_,v⟩ := g.grow (Nat.mul_pos pos (Nat.two_pow_pos n))
    exact ⟨j,by omega,by rw [Nat.pow_succ,←Nat.mul_assoc];exact v⟩

end Rule30.CounterBranch
