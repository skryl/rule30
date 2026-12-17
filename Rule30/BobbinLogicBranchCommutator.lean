import Rule30.BobbinLogicBranchSeries

/-! Basic congruence calculations on words. A central refinement retains
the commutator exactly, even when both arguments are only approximated
at the preceding stage. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Branch
open Action (inv)
set_option Elab.async false

def comm (n : Nat) (a b : Tape) := a++b++inv n a++inv n b

variable {n : Nat} {R S : Rel} {a b c d : Tape}

theorem Valid.refl (h : Valid n R) (u : Tape) : R u u :=
  h.extendsSame (fun _ _ => rfl)

theorem Valid.left (h : Valid n R) (u : Tape) (p : R a b) :
    R (u++a) (u++b) := h.both (h.refl _) p

theorem Valid.right (h : Valid n R) (p : R a b) (u : Tape) :
    R (a++u) (b++u) := h.both p (h.refl _)

theorem Valid.erase (h : Valid n R) (u : Tape) : R (u++inv n u) [] :=
  h.extendsSame (fun s l => (Action.inverse u s n l).1.trans (Action.none s).symm)

theorem Valid.remove (h : Valid n R) (u : Tape) : R (inv n u++u) [] :=
  h.extendsSame (fun s l => (Action.inverse u s n l).2.trans (Action.none s).symm)

theorem Valid.cut (h : Valid n R) {z : Tape} (p : R z []) (u v : Tape) :
    R (u++z++v) (u++v) := by
  simpa only [List.append_nil] using h.right (h.left u p) v

theorem Valid.trim (h : Valid n R) {z : Tape} (p : R z []) (u : Tape) :
    R (u++z) u := by
  simpa only [List.append_nil] using h.left u p

theorem Valid.unique (h : Valid n R) (p : R (a++b) []) :
    R (inv n a) b := by
  refine h.trans (h.sym (h.trim p _)) ?_
  simpa only [List.append_assoc,List.nil_append] using h.right (h.remove a) b

theorem Valid.reverse (h : Valid n R) (p : R a b) : R (inv n a) (inv n b) :=
  h.unique (h.trans (h.right p _) (h.erase _))

theorem Valid.inversePair (h : Valid n R) (u v : Tape) :
    R (inv n (u++v)) (inv n v++inv n u) := by
  apply h.unique
  apply h.trans _ (h.erase u)
  simpa only [List.append_assoc] using h.cut (h.erase v) u (inv n u)

theorem Valid.mirror (h : Valid n R) (u : Tape) :
    R (inv n (inv n u)) u := h.unique (h.remove _)

theorem Valid.emptyLeft (h : Valid n R) (u : Tape) : R (comm n [] u) [] := by
  have p : R (inv n []) [] := h.unique (show R ([]++[] : Tape) [] from h.refl _)
  refine h.trans (h.right (h.left ([]++u) p) _) ?_
  simpa only [List.nil_append,List.append_nil] using h.erase u

theorem Valid.emptyRight (h : Valid n R) (u : Tape) : R (comm n u []) [] := by
  have p : R (inv n []) [] := h.unique (show R ([]++[] : Tape) [] from h.refl _)
  simpa only [comm,List.append_nil] using h.both (h.erase u) p

theorem Valid.cancel (h : Valid n R) (u v : Tape) :
    R (comm n (u++inv n v) v++(v++u)) (u++v) := by
  have g : R (inv n (u++inv n v)) (v++inv n u) :=
    h.trans (h.inversePair _ _) (h.right (h.mirror v) _)
  have x : R (u++inv n v++v) u := by
    simpa only [List.append_assoc] using h.trim (h.remove v) u
  refine h.trans (h.right (h.right (h.both x g) _) _) ?_
  have e : R (inv n v++(v++u)) u := by
    simpa only [List.append_assoc,List.nil_append] using h.right (h.remove v) u
  rw [List.append_assoc (u++_)]
  refine h.trans (h.left _ e) ?_
  simpa only [List.append_assoc] using h.trim (h.remove u) (u++v)

theorem Central.conjugate (l : Central R S) (h : Valid n S) (p : R a b) (w : Tape) :
    S (a++w++inv n a) (b++w++inv n b) := by
  have g : S (a++w++inv n a++b) (b++w) := by
    have e := l p (w++inv n a)
    rw [←List.append_assoc,←List.append_assoc b w] at e
    refine h.trans e ?_
    simpa only [List.append_assoc] using h.trim (h.remove a) (b++w)
  have e := h.right g (inv n b)
  have x : S (a++w++inv n a++b++inv n b) (a++w++inv n a) := by
    simpa only [List.append_assoc] using h.trim (h.erase b) (a++w++inv n a)
  exact h.trans (h.sym x) e

theorem Central.keep (l : Central R S) (h : Valid n S) (p : R a b) (q : R c d) :
    S (comm n a c) (comm n b d) := by
  refine h.trans (h.right (l.conjugate h p c) _) ?_
  simpa only [List.append_assoc,comm] using h.left b (l.conjugate h q (inv n b))

end Rule30.ForwardLoom.Bobbin.Fifo.Branch
