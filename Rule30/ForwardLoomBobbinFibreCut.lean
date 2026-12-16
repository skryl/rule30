import Rule30.ForwardLoomBobbinFibreWindows

/-! A prefix whose two-sweep output contains that same prefix as
any contiguous factor cannot newly expose the Fibonacci phases.
Neither the input length nor either output margin is bounded. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Fibre

structure Stable (b : Bool) (p : Point) (w y : Tape) : Prop where
  longer : ∀ v, y=w++v → ahead b p v=true
  shorter : ∀ d, w=y++d → behind b p d=true

variable {b : Bool} {p : Point} {r : Digit} {w y : Tape}

theorem Stable.gain (h : Stable b p w y) (r : Digit) (v : Tape)
    (e : y++emit p r=w++[r]++v) : ahead b (step p r) v=true := by
  rw [List.append_assoc,List.singleton_append] at e
  rcases List.append_eq_append_iff.mp e with ⟨d,a,c⟩|⟨d,a,c⟩
  · exact center c (h.shorter _ a)
  have g := h.longer _ a
  cases d with
  | nil =>
    rw [List.append_nil] at a
    exact center (d:=[]) c.symm (h.shorter _ (by rw [a,List.append_nil]))
  | cons i d =>
    rw [List.cons_append,List.cons.injEq] at c
    obtain ⟨rfl,rfl⟩ := c
    exact continueLead g

theorem Stable.next (h : Stable b p w y) (r : Digit) :
    Stable b (step p r) (w++[r]) (y++emit p r) := by
  refine ⟨h.gain r,fun d e => ?_⟩
  by_cases a : step p r=target b
  · apply Classical.byContradiction
    intro f
    simp only [behind,a,bne_self_eq_false,Bool.false_or,Bool.not_eq_true,
      Bool.not_eq_false] at f
    have u : d.all (letters b)=true := by simpa using f
    rcases List.eq_nil_or_concat d with g|⟨v,i,g⟩
    · subst d
      rw [List.append_nil] at e
      exact different (h.gain r [] (by rw [List.append_nil,e])) a
    rw [List.concat_eq_append] at g
    subst d
    rw [List.all_append,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at u
    rw [←List.append_assoc] at e
    have q : r=i := by
      have t := congrArg List.reverse e
      simpa using (List.cons.inj (by simpa using t :
        r::w.reverse=i::(y++emit p r++v).reverse)).1
    subst i
    obtain ⟨c,l⟩ := inverse b p r u.2 a
    have k := List.append_cancel_right e
    rw [List.append_assoc] at k
    have z := h.shorter _ k
    rw [behind,c,List.all_append,u.1] at z
    rw [c] at l
    simp [l] at z
  simp [behind,a]

theorem Stable.start (b : Bool) (p : Point) (d : Tape) (a : p≠target b) :
    Stable b p d [] := by
  constructor
  · intro v e
    have u := (List.append_eq_nil_iff.mp e.symm).2
    simp [ahead,a,u]
  intro w _
  simp [behind,a]

theorem preserved (b : Bool) (p : Point) (d w : Tape) (a : p≠target b) :
    Stable b (finish p w) (d++w) (output p w) := by
  have z : ∀v : Tape, Stable b (finish p v.reverse) (d++v.reverse) (output p v.reverse) := by
    intro v
    induction v with
    | nil => rw [List.reverse_nil,List.append_nil];exact Stable.start _ _ _ a
    | cons r v ih =>
      rw [List.reverse_cons,next,more,←List.append_assoc]
      exact ih.next _
  simpa using z w.reverse

theorem obstruction (b : Bool) (p : Point) (w d e : Tape)
    (h : output p w=d++w++e) (a : finish p w=target b) : p=target b := by
  apply Classical.byContradiction
  intro f
  exact different ((preserved b p d w f).longer _ h) a

theorem switch (b : Bool) (w d e : Tape)
    (h : Action.act w (pair (target (!b)))=pair (target b)) :
    Action.below w (pair (target (!b)))≠d++w++e := by
  rw [←unpack] at h
  intro q
  have f := obstruction b _ _ _ _ q (pack h)
  cases b <;> contradiction

end Rule30.ForwardLoom.Bobbin.Fifo.Fibre
