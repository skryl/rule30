import Rule30.BobbinLogicBranchIsolate

/-! Every abelian quotient of a finite-depth phase action has exponent
five. This includes the local-change congruence on each branch. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Branch
open Action (rep)
set_option Elab.async false

variable {n : Nat} {R : Rel} {u v w : Tape}

def Swap (R : Rel) (u v : Tape) := R (u++v) (v++u)

theorem Swap.product (p : Swap R u v) (q : Swap R u w) (h : Valid n R) :
    Swap R u (v++w) := by
  have e := h.right p w
  have g := h.left v q
  simp only [List.append_assoc] at e g
  simpa only [Swap,List.append_assoc] using h.trans e g

theorem cross (h : Valid n R) (p : R [0,3] [3,0]) (i j : Digit) : Swap R [i] [j] := by
  refine h.trans (h.both (simplify h p i) (simplify h p j))
    (h.trans ?_ (h.sym (h.both (simplify h p j) (simplify h p i))))
  have a : Swap R [0] [3] := p
  have b : Swap R [3] [0] := h.sym p
  unfold normal
  split <;> split
  · exact h.refl _
  · split
    · exact b.product b h
    · exact b
  · split
    · exact h.sym (b.product b h)
    · split <;> exact h.refl _
  · split
    · exact a
    · split <;> exact h.refl _

theorem abelian (h : Valid n R) (p : R [0,3] [3,0]) : Abelian R := by
  have f (j : Digit) (u : Tape) : Swap R [j] u := by
    induction u with
    | nil => exact h.refl _
    | cons i u ih => exact (cross h p j i).product ih h
  intro u v
  induction u with
  | nil => rw [List.nil_append,List.append_nil];exact h.refl _
  | cons i u ih =>
    have e : Swap R v [i] := h.sym (f i v)
    exact h.sym (e.product (h.sym ih) h)

theorem Valid.rep (h : Valid n R) (p : R u v) (k : Nat) :
    R (Action.rep u k) (Action.rep v k) := by
  induction k with
  | zero => exact h.refl _
  | succ k ih => exact h.both p ih

theorem distribute (h : Valid n R) (p : Abelian R) (u v : Tape) (k : Nat) :
    R (rep (u++v) k) (rep u k++rep v k) := by
  induction k with
  | zero => exact h.refl _
  | succ k ih =>
    rw [rep,rep,rep]
    refine h.trans (h.left _ ih) ?_
    simpa only [List.append_assoc] using h.left u (h.right (p v (rep u k)) (rep v k))

theorem powerFive (n : Nat) (R : Rel) (h : Valid n R) (p : Abelian R) (w : Tape) :
    R (rep w 5) [] := by
  induction n generalizing R w with
  | zero =>
    exact h.extendsSame (fun s l => by rw [List.eq_nil_of_length_eq_zero l];rfl)
  | succ n ih =>
    have x : R (rep [0] 5) [] := by
      obtain ⟨u,q,z,b⟩ := all (sameValid n) (fun j=>rep [j] 5) (fun _=>[])
        (fun j => ih _ (localValid (sameValid n) j)
          (abelian (localValid (sameValid n) j) (isolate n j)) [j])
      refine h.trans (h.sym (h.right (z R h p) _)) (h.extendsSame ?_)
      intro s l
      match s with
      | [] => contradiction
      | i::s =>
        have a : Quiet [0] := by unfold Quiet;decide
        have e : sec [0] i=[i] := (show ∀j : Digit,sec [0] j=[j] by decide) i
        change (send i (u++rep [0] 5)).write::Action.act (sec (u++rep [0] 5) i) s=
          i::Action.act [] s
        rw [(q.append (a.rep 5)) i,sec.append q,sec.rep a,e]
        exact congrArg (List.cons i) (b i _ (by simpa using l))
    have letter (i : Digit) : R (rep [i] 5) [] := by
      refine h.trans (h.rep (simplify h (p [0] [3]) i) 5) ?_
      unfold normal
      split
      · exact h.extendsSame (noShift _)
      split
      · exact h.trans (distribute h p [0] [0] 5) (h.both x x)
      exact x
    induction w with
    | nil => exact h.refl _
    | cons i w e => exact h.trans (distribute h p [i] w 5) (h.both (letter i) e)

end Rule30.ForwardLoom.Bobbin.Fifo.Branch
