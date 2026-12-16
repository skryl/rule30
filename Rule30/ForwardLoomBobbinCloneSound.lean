import Rule30.ForwardLoomBobbinCloneAdvance

/-! Full runs of the auxiliary queue and last-crossing tests. Induction
on the input prefix reduces every positive output surplus to one
of the finite one-letter checks. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Clone
open Action (act below rep)
set_option Elab.async false

theorem accept_ok (v : Node) (h : accept v=true) : Ready v := by
  rw [accept,Bool.and_eq_true] at h
  exact ⟨guess v.1,h.2,h.1⟩

theorem path_ok (k : Nat) (v : Node) (h : path k v=true) : Ready (gen v k) := by
  induction k generalizing v with
  | zero => exact accept_ok _ h
  | succ k ih =>
    rw [path,Bool.or_eq_true] at h
    rcases h with e|e
    · exact (accept_ok _ e).grows _
    exact ih _ e

theorem seed_ok (r : Digit) (s x y : Tape) (h : seeds r s (x++r::y)=true) :
    Ready (gen (s,y) 58) := by
  induction x with
  | nil =>
    rw [List.nil_append,seeds,Bool.and_eq_true] at h
    have a := h.1
    simp only [bne_self_eq_false,Bool.false_or] at a
    exact path_ok _ _ a
  | cons c x ih =>
    rw [List.cons_append,seeds,Bool.and_eq_true] at h
    exact ih h.2

variable {s x y w : Tape}

theorem one (h : profile s=true) (r : Digit) (e : below [r] s=x++r::y) :
    Ready (gen (act [r] s,y) 58) := by
  have d : ∀q : Digit,q ∈ ([0,1,2,3,4] : Tape) := by decide
  have a := List.all_eq_true.mp h r (d r)
  simp only [arc_eq,e] at a
  exact seed_ok _ _ _ _ a

theorem surplus (h : ∀s : Tape,s.length≤4 → profile s=true)
    (l : s.length≤4) (e : below w s=w++y) : Ready (gen (act w s,y) 58) := by
  generalize a : w.length=n
  induction n generalizing w y with
  | zero =>
    have f := List.eq_nil_of_length_eq_zero a
    rw [f,empty,List.nil_append] at e
    rw [←e]
    exact (Ready.nil _).grows _
  | succ n ih =>
    obtain ⟨v,r,rfl,u⟩ := Action.split a
    have z := h (act v s) (by rw [Action.length];exact l)
    rw [Action.append]
    rw [below.product,List.append_assoc,List.singleton_append] at e
    rcases List.append_eq_append_iff.mp e with ⟨t,_,g⟩|⟨t,d,g⟩
    · exact one z r g
    cases t with
    | nil =>
      rw [List.nil_append] at g
      exact one (x:=[]) z r g.symm
    | cons c t =>
      rw [List.cons_append,List.cons.injEq] at g
      have b := carry (ih d u)
      rw [step_eq] at b
      rw [g.2,g.1]
      exact b

end Rule30.ForwardLoom.Bobbin.Fifo.Clone
