import Rule30.TwoFeedbackControlGate

/-!
A compiler for the full set of four-state maps available to these
three return words. The library below contains all 60 possible maps
plus four empty entries at the forbidden permutations. A constant
low output bit permits arbitrary dependence of the high output bit
on both input bits, always in exactly six slots.
-/
namespace Rule30.Two.Feedback.Control

def eval : Word → Level → Level
  | [],l => l
  | q::qs,l => eval qs (act q l)

abbrev Tri (f : Level → Level) :=
  low (f 0)=low (f 2) ∧ low (f 1)=low (f 3)

abbrev OneToOne (f : Level → Level) :=
  ∀ i j, f i=f j → i=j

abbrev Allowed (f : Level → Level) :=
  Tri f ∧ (OneToOne f → ∀ i, f i=i+f 0)

def pair (b c : Bool) : Level :=
  ⟨b.toNat+2*c.toNat,by cases b <;> cases c <;> decide⟩

theorem pair_bits (l : Level) : pair (low l) (high l)=l := by decide +revert

theorem read_bits (b c : Bool) : low (pair b c)=b ∧ high (pair b c)=c := by decide +revert

private def table (a b : Level) (c d : Bool) (i : Level) :=
  [a,b,pair (low a) c,pair (low b) d][i.val]!

private def library : Array Word := #[
  [2,1,1,0,2,0], [0,1,2,0,1,0], [1,0,2,0,1,0], [2,2,0,2,2,0],
  [1,1,0,0], [0,1,0,0], [1,0,0,0], [0,0,0,0],
  [0,1,0,2,2,0], [1,1,0,2,2,0], [0,2,2,0,1,0], [1,2,2,0,1,0],
  [0,1,0,1,0,0], [1,1,1,0], [], [1,0,1,0],
  [1,1,1,0,0], [0,1,0,1,0,0,0], [1,0,1,0,0], [],
  [2,1,2,2,0,1], [0,1,2,2,0,1], [1,0,2,2,0,1], [2,2,0,2,0,2],
  [0,1,0,0,0], [1,1,0,0,1], [0], [1],
  [0,1,0,2,2,2], [1,1,0,2,0,2], [0,2,2,2,0,1], [1,2,2,2,0,1],
  [1,2,2,0,2,0], [0,2,2,0,2,0], [1,1,0,1,2,0], [0,1,0,1,2,0],
  [1,0,1,0,0,0], [], [1,1,0,1], [0,1,0,1],
  [2,2,2,0,1,0], [1,0,2,2,2,0], [0,1,2,2,2,0], [1,2,2,0,2,1],
  [0,0], [1,0], [0,1], [1,1],
  [1,0,0], [0,0,0], [1,1,0], [0,1,0],
  [1,2,2,0,2,2], [0,2,2,0,2,2], [1,1,0,2,0,1], [0,1,0,2,0,1],
  [], [1,0,1], [0,1,0,1,0], [1,1,1],
  [2,2,0,2,0,1], [1,0,2,2,0,2], [0,1,2,2,0,2], [2,1,2,2,0,2]]

def compile (f : Level → Level) : Word :=
  library[16*(f 0).val+4*(f 1).val+2*(high (f 2)).toNat+(high (f 3)).toNat]!

private theorem reconstruct (f : Level → Level) (t : Tri f) :
    table (f 0) (f 1) (high (f 2)) (high (f 3))=f := by
  funext i
  have h : ∀ j : Level, j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide
  rcases h i with rfl|rfl|rfl|rfl
  · rfl
  · rfl
  · change pair (low (f 0)) (high (f 2))=_
    rw [t.1,pair_bits]
  change pair (low (f 1)) (high (f 3))=_
  rw [t.2,pair_bits]

set_option maxHeartbeats 1500000 in
private theorem checked (a b : Level) (c d : Bool) :
    let f := table a b c d
    Allowed f → 0<(compile f).length ∧ (compile f).length≤7 ∧
      (low (f 0)=low (f 1) → (compile f).length=6) ∧
      ∀ i, eval (compile f) i=f i := by
  decide +revert +kernel

theorem compiler {f : Level → Level} (h : Allowed f) :
    0<(compile f).length ∧ (compile f).length≤7 ∧
      (low (f 0)=low (f 1) → (compile f).length=6) ∧ eval (compile f)=f := by
  have p := checked (f 0) (f 1) (high (f 2)) (high (f 3))
  rw [reconstruct f h.1] at p
  obtain ⟨u,v,w,g⟩ := p h
  exact ⟨u,v,w,funext g⟩

theorem parity (w : Word) (i j : Level) (h : low i=low j) : low (eval w i)=low (eval w j) := by
  induction w generalizing i j with
  | nil => exact h
  | cons q qs ih =>
    have a : ∀ q i j, low i=low j → low (act q i)=low (act q j) := by decide
    exact ih _ _ (a q i j h)

private theorem rotate (w : Word) (h : OneToOne (eval w)) : ∃ k : Level, ∀ i, eval w i=i+k := by
  induction w with
  | nil => exact ⟨0,by decide⟩
  | cons q qs ih =>
    have a : ∀ q : Letter, q=0 ∨ q=1 ∨ q=2 := by decide
    rcases a q with rfl|rfl|rfl
    · have b : ∀ i, act 0 (i+3)=i := by decide
      have c : OneToOne (eval qs) := by
        intro i j e
        have r : i+3=j+3 := h _ _ (by rw [eval,eval,b,b];exact e)
        simpa only [b] using congrArg (act 0) r
      obtain ⟨k,g⟩ := ih c
      have d : ∀ i k, act 0 i+k=i+(1+k) := by decide
      exact ⟨1+k,by intro i;rw [eval,g,d]⟩
    · exact False.elim ((by decide : (1:Level)≠3) (h _ _ rfl))
    exact False.elim ((by decide : (0:Level)≠1) (h _ _ rfl))

theorem precise (f : Level → Level) : (∃ w, eval w=f) ↔ Allowed f := by
  constructor
  · rintro ⟨w,rfl⟩
    refine ⟨⟨parity w _ _ rfl,parity w _ _ rfl⟩,?_⟩
    intro h i
    obtain ⟨k,e⟩ := rotate w h
    rw [e,e,(by decide : ∀ k : Level, 0+k=k)]
  intro h
  exact ⟨_,(compiler h).2.2.2⟩

def classify (b : Bool) (f : Level → Bool) (i : Level) := pair b (f i)

theorem available (b : Bool) (f : Level → Bool) : Allowed (classify b f) := by
  refine ⟨⟨by simp [classify,(read_bits _ _).1],by simp [classify,(read_bits _ _).1]⟩,?_⟩
  intro h
  have a : ∀ i j k : Bool, i=j ∨ i=k ∨ j=k := by decide
  rcases a (f 0) (f 1) (f 2) with e|e|e
  · exact False.elim ((by decide : (0:Level)≠1) (h _ _ (congrArg (pair b) e)))
  · exact False.elim ((by decide : (0:Level)≠2) (h _ _ (congrArg (pair b) e)))
  exact False.elim ((by decide : (1:Level)≠2) (h _ _ (congrArg (pair b) e)))

theorem uniform (b : Bool) (f : Level → Bool) :
    (compile (classify b f)).length=6 ∧ eval (compile (classify b f))=classify b f := by
  obtain ⟨_,_,u,v⟩ := compiler (available b f)
  exact ⟨u (by simp [classify,(read_bits _ _).1]),v⟩

end Rule30.Two.Feedback.Control
