import Rule30.ForwardLoomReelDetector

/-! Diagnostic interventions at an aligned station. An external
overwrite changes precisely one record. No intervention belongs
to the ordinary evolution or to the draining certificate. -/
namespace Rule30.ForwardLoom.Reel

def replace (s : Stream) (r : Int) (a : Record) : Stream :=
  fun i => if i=r then a else s i

def patch (f : Labels) (r : Int) (a : Record) : Labels := fun i =>
  if i= -17*r then a.payload
  else if i= -17*r-1 then a.flag
  else f i

def writing (x : Row) (j : Int) (a : Record) : Row := fun i =>
  if i=port j then a.payload
  else if i=port j-26 then a.flag
  else x i

variable {f : Labels} {s : Stream} {x : Row} {j : Int}

theorem Has.patch (h : Has f s) (r : Int) (a : Record) :
    Has (Reel.patch f r a) (replace s r a) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i e
    rw [Reel.patch,if_neg (by omega),if_neg (by omega),h.1.1 _ e]
  · intro i e
    rw [Reel.patch,if_neg (by omega),if_neg (by omega),h.1.2 _ e]
  · intro i
    rw [Reel.patch,replace]
    by_cases q : i=r
    · subst i;rw [if_pos rfl,if_pos rfl]
    rw [if_neg (by omega),if_neg (by omega),if_neg q,h.2.1]
  intro i
  rw [Reel.patch,replace,if_neg (by omega)]
  by_cases q : i=r
  · subst i;rw [if_pos rfl,if_pos rfl]
  rw [if_neg (by omega),if_neg q,h.2.2]

theorem overwrite (f : Labels) (j : Int) (a : Record) :
    writing (row f) j a=row (patch f (-j) a) := by
  funext i
  rw [writing]
  split
  · subst i
    rw [show port j=26*(-17*(-j)) by unfold port;omega,literal,patch,if_pos rfl]
  split
  · subst i
    rw [show port j-26=26*(-17*(-j)-1) by unfold port;omega,literal,patch,
      if_neg (by omega),if_pos rfl]
  apply Classical.byContradiction
  intro bad
  obtain ⟨e,d⟩ := (fixed _ _ _).mp bad
  apply d
  unfold port at *
  rw [patch,if_neg (by omega),if_neg (by omega)]

theorem oneCell {a : Record} (h : sense x j a) (b : Record) (e : a.flag=b.flag)
    (i : Int) : writing x j b i=if i=port j then b.payload else x i := by
  rw [writing]
  split
  · rfl
  split
  · subst i;exact e.symm.trans h.1.symm
  rfl

theorem Has.replayed (h : Has f s) (k t : Nat) (j p : Int) (a b : Record) :
    (alert b).fires (look (run (writing (run (row f) (period*k)) j a) t) p) ↔
      ∃n,t=period*n ∧ (if ↑n-p= -j then a else s (↑n-p+↑k))=b := by
  rw [conveyor,overwrite]
  exact ((h.moved k).patch (-j) a).station t p b

theorem Has.changed (h : Has f s) (k : Nat) (j : Int) (a : Record)
    (q : (s (↑k-j)).flag=a.flag) (i : Int) :
    writing (run (row f) (period*k)) j a i=
      if i=port j then a.payload else run (row f) (period*k) i := by
  exact oneCell ((h.inOrder k j _).mpr rfl) a q i

end Rule30.ForwardLoom.Reel
