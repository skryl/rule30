import Rule30.CopperGuardSuffixDeadline

/-!
A finite-state filter cannot have more than m distinct first acceptance
dates pending at any single cut. No effectiveness hypothesis about the
filter occurs, and silent inputs need not be recognized correctly.
-/
namespace Rule30.Copper.GuardSuffix
variable {m : Nat}
variable {α β : Type}

variable (d : Filter m) (x y : Entry m) {t u v : Nat}

def Strike (t : Nat) := path d x t≠none ∧ path d x (t+1)=none

theorem awake (e : Strike d x t) (l : u≤t) : ∃i, path d x u=some i := by
  cases g : path d x u with
  | none =>
    have h := latch d x g (t-u)
    rw [Nat.add_sub_of_le l] at h
    exact (e.1 h).elim
  | some i => exact ⟨i,rfl⟩

theorem ordered (a : x.start≤u) (b : y.start≤u)
    (l : u≤t) (p : path d x u=path d y u) (e : Strike d x t) (f : Strike d y v) :
    v≤t := by
  by_cases h : v≤t
  · exact h
  have r := join d x y a b p (t+1-u)
  rw [Nat.add_sub_of_le (by omega),e.2] at r
  obtain ⟨i,g⟩ := awake d y f (show t+1≤v by omega)
  rw [g] at r
  contradiction

namespace Calendar

variable (c : Calendar α β) (q : α → Entry m)

def Marks :=
  (∀ x, (q x).start=c.start x) ∧
  ∀ z, c.valid z=true → Strike d (q z.1) (c.date z)

theorem capacity (h : c.Marks d q) : c.Width m 0 := by
  intro n _ xs g
  have live (i : Nat) (a : i<xs.length) :
      (q xs[i].1).start≤n ∧ n≤c.date xs[i] ∧
        Strike d (q xs[i].1) (c.date xs[i]) ∧ ∃b, path d (q xs[i].1) n=some b := by
    have e := g.1 _ (List.getElem_mem a)
    simp only [crosses,Bool.and_eq_true,decide_eq_true_eq] at e
    have f := h.2 _ e.1.1
    exact ⟨by rw [h.1]; exact e.1.2,e.2,f,awake _ _ f e.2⟩
  let color (z : α × β) := match path d (q z.1) n with
    | none => m
    | some i => i.val
  apply Rotor.Front.Pair.Compass.Triad.numbers
    (fun i => if a : i<xs.length then color xs[i] else m) _ _
  · intro i a
    obtain ⟨_,_,_,s,r⟩ := live i a
    rw [dif_pos a]
    simp only [color,r]
    exact s.isLt
  intro i j a b e
  obtain ⟨u,l,f,s,r⟩ := live i a
  obtain ⟨v,w,k,t,p⟩ := live j b
  rw [dif_pos a,dif_pos b] at e
  simp only [color,r,p] at e
  have eq := r.trans ((congrArg some (Fin.ext e)).trans p.symm)
  exact g.2 i j a b (Nat.le_antisymm
    (ordered d _ _ v u w eq.symm k f) (ordered d _ _ u v l eq f k))

theorem finite (h : c.Marks d q) : c.Deadline m :=
  c.deadline 0 (c.capacity d q h)

end Calendar

end Rule30.Copper.GuardSuffix
