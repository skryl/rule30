import Rule30.ForwardLoomBobbinDifference

/-! A central series for finite-depth actions. At level zero the
actions agree. Each further level allows a discrepancy which one
commutation moves down to the previous level. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Action

def Near (k : Nat) : Nat → Tape → Tape → Prop
  | 0,u,v => ∀x,x.length=k → act u x=act v x
  | n+1,u,v => ∀w,Near k n (u++w++v) (v++w++u)

variable {k n : Nat} {a b c d : Tape}

theorem Near.refl (k n : Nat) (a : Tape) : Near k n a a := by
  induction n generalizing a with
  | zero => exact fun _ _=>rfl
  | succ n ih => exact fun _=>ih _

theorem Near.symm (h : Near k n a b) : Near k n b a := by
  induction n generalizing a b with
  | zero => exact fun x l=>(h x l).symm
  | succ n ih => exact fun w=>ih (h w)

theorem Near.promote (h : Near k 0 a b) (m : Nat) : Near k m a b := by
  induction m generalizing a b with
  | zero => exact h
  | succ m ih =>
    intro w
    apply ih
    intro x l
    simp only [append]
    rw [h x l,h _ (by rw [length,length,l])]

theorem Near.trans (h : Near k n a b) (g : Near k n b c) : Near k n a c := by
  have aux (i : Nat) :
      (∀{r s u},Near k i r s → Near k i s u → Near k i r u) ∧
      (∀{r s u v},Near k i r s → Near k i u v → Near k i (r++u) (s++v)) := by
    induction i with
    | zero =>
      refine ⟨fun f t x l=>(f x l).trans (t x l),?_⟩
      intro r s u v p q x l
      rw [append,append,p x l,q _ (by rw [length,l])]
    | succ i ih =>
      constructor
      · intro r s u f t w
        have v := f (w++u++inv k s)
        have z := ih.2 (t w) (Near.refl k i (inv k s++r))
        have a : Near k 0 (r++w++u) (r++(w++u++inv k s)++s) := by
          intro x l
          have e := (inverse s (act u (act w (act r x))) k (by simp only [length,l])).2
          simp only [append] at e ⊢
          exact e.symm
        have b : Near k 0 (u++w++s++(inv k s++r)) (u++w++r) := by
          intro x l
          have e := (inverse s (act w (act u x)) k (by simp only [length,l])).1
          simp only [append] at e ⊢
          rw [e]
        apply ih.1 (a.promote i)
        apply ih.1 v
        apply ih.1 _ (b.promote i)
        simpa only [List.append_assoc] using z
      · intro r s u v f t w
        have a := ih.2 (Near.refl k i r) (t (w++s))
        have b := ih.2 (f (v++w)) (Near.refl k i u)
        simp only [List.append_assoc] at a b ⊢
        exact ih.1 a b
  exact (aux n).1 h g

theorem Near.prod (h : Near k n a b) (g : Near k n c d) :
    Near k n (a++c) (b++d) := by
  induction n generalizing a b c d with
  | zero =>
    intro x l
    rw [append,append,h x l,g _ (by rw [length,l])]
  | succ n ih =>
    intro w
    have v := ih (Near.refl k n a) (g (w++b))
    have u := ih (h (d++w)) (Near.refl k n c)
    simp only [List.append_assoc] at v u ⊢
    exact v.trans u

theorem Near.power (h : Near k n a b) (m : Nat) :
    Near k n (rep a m) (rep b m) := by
  induction m with
  | zero => exact Near.refl _ _ _
  | succ m ih => exact h.prod ih

theorem Near.reverse (h : Near k n a b) (i : Nat) : Near k n (inv i a) (inv i b) :=
  h.power _

theorem Near.right (h : Near k n a b) (u : Tape) :
    Near k n (a++u) (b++u) := h.prod (Near.refl _ _ _)

theorem Near.left (h : Near k n a b) (u : Tape) :
    Near k n (u++a) (u++b) := (Near.refl _ _ _).prod h

theorem cancelLR (a : Tape) (k n : Nat) : Near k n (a++inv k a) [] :=
  Near.promote (fun x l=>by rw [none];exact (inverse a x k l).1) n

theorem cancelRL (a : Tape) (k n : Nat) : Near k n (inv k a++a) [] :=
  Near.promote (fun x l=>by rw [none];exact (inverse a x k l).2) n

def conj (k : Nat) (a x : Tape) := a++x++inv k a

theorem Near.conjugate (h : Near k (n+1) a b) (g : Near k n c d) :
    Near k n (conj k a c) (conj k b d) := by
  have e := (cancelRL b k n).symm.left (a++c++inv k a)
  have v := h (c++inv k a++inv k b)
  have q := (h.reverse k) []
  rw [List.append_nil,List.append_nil] at q
  have y := (q.left (b++c)).right a
  have r := (cancelRL a k n).left (b++c++inv k b)
  have z := (g.left b).right (inv k b)
  simp only [List.append_nil,List.append_assoc,conj] at e v y r z ⊢
  exact e.trans (v.trans (y.trans (r.trans z)))

end Rule30.ForwardLoom.Bobbin.Fifo.Action
