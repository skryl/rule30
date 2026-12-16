import Rule30.ForwardLoomBobbinWrapStable

/-! At a partial consumption x of x ++ y, the current increment is
y ++ F(x). If the cursor at this position is 4444 then the first sweep
of y ends at the first exit phase of the entire generation. Following
F(x) from there yields the fifth cursor. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Wrap
open Action (act below)
open Clone (Node)
set_option Elab.async false

theorem trail_eq (p : Tape) (d : Digit) (w : Tape) :
    (trail p d w).2=(act w p,below w p) := by
  induction w generalizing p d with
  | nil => rw [Action.none,Clone.empty];rfl
  | cons r w ih =>
    rw [trail]
    simp only [Clone.arc_eq,ih]
    rw [show r::w=[r]++w from rfl,Action.append,below.product]

theorem visit_eq (v : Node) : (visit v).2=Clone.advance v := by
  rw [visit,trail_eq,Clone.advance,Clone.arc_eq]

theorem trail_ok (p : Tape) (d : Digit) (x y : Tape) (k : y≠[])
    (h : (trail p d (x++y)).1=true) (e : act x p=four) :
    (send d (below x p)).write≠4 := by
  induction x generalizing p d with
  | nil =>
    rw [Action.none] at e
    cases y with
    | nil => contradiction
    | cons r y =>
      rw [List.nil_append,trail,e] at h
      simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,ne_eq,
        not_true_eq_false,false_or] at h
      rw [Clone.empty,send.nil]
      exact h.1
  | cons r x ih =>
    rw [List.cons_append,trail] at h
    simp only [Clone.arc_eq,Exact.sendFast.eq,Bool.and_eq_true] at h
    rw [show r::x=[r]++x from rfl,Action.append] at e
    rw [show r::x=[r]++x from rfl,below.product,send.append]
    exact ih _ _ h.2 e

theorem visit_ok {v : Node} (h : (visit v).1=true) (i : Nat)
    (l : i<v.2.length) : Clear (Clone.run v i) := by
  obtain ⟨s,w⟩ := v
  have d : ∃ x y : Tape, w=x++y ∧ x.length=i :=
    ⟨w.take i,w.drop i,(List.take_append_drop i w).symm,
      by rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt l)]⟩
  obtain ⟨x,y,rfl,d⟩ := d
  change i<(x++y).length at l
  have k : y≠[] := by
    intro f
    rw [f,List.append_nil,d] at l
    exact Nat.lt_irrefl _ l
  rw [←d,Clone.eaten]
  intro e
  change act x s=four at e
  change (send 4 (y++below x s)).write≠4
  have b : (send (s.headD 0) (x++y)).write=(send 4 y).write := by
    cases s with
    | nil => contradiction
    | cons p s =>
      rw [act] at e
      have f : (send p x).write=4 := (List.cons.inj e).1
      rw [List.headD_cons,send.append,f];rfl
  rw [visit,Exact.sendFast.eq] at h
  have z := trail_ok s _ x y k h e
  rw [b] at z
  rw [send.append]
  exact z

end Rule30.ForwardLoom.Bobbin.Fifo.Wrap
