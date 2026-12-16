import Rule30.PentaFrame

/-! On a full scan the directory supplies the next word. A wrapped
prefix has one extra layer. Reading just this prefix rotates its
contents behind the rest of the tape. -/
namespace Rule30.Penta
variable {α : Type} [DecidableEq α]
variable {c : Controller α} {q r : Bool} {w z : List α}

theorem parallel (P u v x y : Tape) (a : send P 0 u=⟨0,x⟩)
    (b : send P 0 v=⟨0,y⟩) : send P 0 (u++v)=⟨0,x++y⟩ := by
  rw [send.append,a]
  change pre x (send P 0 v)=_
  rw [b];rfl

theorem Scan.feed (S : List α) (all : ∀a,a∈S) (l : Legal c)
    {wrap : Bool} (h : Scan c wrap q w r z) :
    let P := program S c
    ∃u,Maps P (ambient S q) (ambient S r) (encode S c w) u ∧
      (if wrap then send P 0 u=⟨0,encode S c z⟩ else u=encode S c z) := by
  induction h with
  | nil =>
    refine ⟨[],Maps.blank _ _,?_⟩
    split <;> rfl
  | @cons a q w t z hw hr hv _ ih =>
    obtain ⟨u,e,f⟩ := ih
    have g := frameRun S c l q a (all a) hv
    simp only [exit,emit,hr,hw,Bool.false_eq_true,↓reduceIte] at g
    refine ⟨_,g.join e,?_⟩
    rw [encode.append]
    cases wrap
    · exact congrArg (encode S c (c.output q a)++·) f
    exact parallel _ _ _ _ _ (unlock _ 0 0 _) f

omit [DecidableEq α] in
theorem plainEnd (S : List α) : rotated S false=ambient S false := by
  have e : idle S++[0]=0::idle S := by rw [idle,←List.replicate_succ',List.replicate_succ]
  rw [rotated,List.append_assoc,e]
  rfl

omit [DecidableEq α] in
theorem loop (S : List α) (q : Bool) :
    0::rotated S q=ambient S q++[0] := rfl

theorem Cycle.scan (S : List α) (all : ∀a,a∈S) (l : Legal c) (h : Cycle c w z) :
    let P := program S c
    ∃q x u y,Maps P (ambient S q) (rotated S q) (encode S c w) (u++y) ∧
      send P 0 u=⟨0,x⟩ ∧ encode S c z=y++x := by
  cases h with
  | @plain a k x b y h g =>
    obtain ⟨u,f,t⟩ := h.feed S all l
    obtain ⟨v,d,e⟩ := g.feed S all l
    have j : v=encode S c y := e
    subst v
    refine ⟨false,encode S c x,u,encode S c y,?_,t,encode.append _ _ _ _⟩
    rw [plainEnd,encode.append]
    exact f.join d
  | @global a k x b y q e h g he hv =>
    obtain ⟨u,f,t⟩ := h.feed S all l
    obtain ⟨v,d,j⟩ := g.feed S all l
    have m : v=encode S c y := j
    subst v
    have p := frameRun S c l q e (all e) hv
    simp only [exit,emit,he,↓reduceIte] at p
    have r := (f.join d).join p
    refine ⟨q,encode S c x,u,encode S c y++encode S c (c.output q e),?_,t,?_⟩
    · rw [encode.append,encode.append]
      have z : encode S c [e]=frame S c e := by
        rw [encode,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rw [z,←List.append_assoc]
      exact r
    rw [encode.append,encode.append]

end Rule30.Penta
