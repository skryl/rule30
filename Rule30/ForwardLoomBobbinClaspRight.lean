import Rule30.ForwardLoomBobbinClaspCheck

/-! The forward half of an alignment imposes a condition on the
left fringe. The upper bound applies at every partial consumption,
including those strictly between generation boundaries. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Clasp
open Action (act below)
open Clone (Node)
open Spool (high)
set_option Elab.async false

theorem tag_bound (p : Tape) : tag p≤2 := Nat.min_le_left _ _

theorem grade_bound (v : Node) : grade v≤2 := by
  rw [grade]
  split
  · exact tag_bound _
  rw [band];split
  · split <;> decide
  decide

theorem final_bound {v : Node} (h : Wrap.frozen v=true) (i : Nat) :
    grade (Clone.run v i)≤tag v.1 := by
  by_cases k : v.1=high
  · rw [k,show tag high=2 by decide]
    exact grade_bound _
  have e := ((Wrap.stable_of_frozen h).run i).1
  rw [grade]
  split
  · rw [e];exact Nat.le_refl _
  rw [band,e]
  simp only [beq_iff_eq,k,if_false]
  exact Nat.zero_le _

theorem east_eq (p : Tape) (d : Digit) (w : Tape) :
    (east p d w).2=(act w p,below w p) := by
  induction w generalizing p d with
  | nil => rw [Action.none,Clone.empty];rfl
  | cons r w ih =>
    rw [east]
    simp only [Clone.arc_eq,ih]
    rw [show r::w=[r]++w from rfl,Action.append,below.product]

theorem ahead_eq (v : Node) : (ahead v).2=Clone.advance v := by
  rw [ahead,east_eq,Clone.advance,Clone.arc_eq]

theorem east_bound (p : Tape) (d : Digit) (x y : Tape) (k : y≠[]) :
    band (act x p) (send d (below x p)).write≤(east p d (x++y)).1 := by
  induction x generalizing p d with
  | nil =>
    cases y with
    | nil => contradiction
    | cons r y =>
      rw [Action.none,Clone.empty,send.nil,List.nil_append,east]
      exact Nat.le_max_left _ _
  | cons r x ih =>
    change band (act ([r]++x) p) (send d (below ([r]++x) p)).write≤
      (east p d ((r::x)++y)).1
    rw [Action.append,below.product,send.append,List.cons_append,east]
    simp only [Clone.arc_eq,Exact.sendFast.eq]
    exact Nat.le_trans (ih _ _) (Nat.le_max_right _ _)

theorem ahead_bound (v : Node) (i : Nat) (l : i<v.2.length) :
    grade (Clone.run v i)≤(ahead v).1 := by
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
  have r : y++below x s≠[] := fun h=>k (List.append_eq_nil_iff.mp h).1
  simp only [grade,beq_iff_eq,r,if_false,ahead,Exact.sendFast.eq]
  by_cases u : act x s=high
  · have b : (send (s.headD 0) (x++y)).write=(send 4 y).write := by
      cases s with
      | nil => contradiction
      | cons p s =>
        rw [act] at u
        have f : (send p x).write=4 := (List.cons.inj u).1
        rw [List.headD_cons,send.append,f];rfl
    rw [b,Wrap.write_append]
    exact east_bound _ _ _ _ k
  simp only [band,beq_iff_eq,u,if_false]
  exact Nat.zero_le _

theorem upper_bound (v : Node) (n i : Nat) :
    grade (Clone.run v i)≤upper n v := by
  induction n generalizing v i with
  | zero => exact grade_bound _
  | succ n ih =>
    rw [upper]
    split
    · rename_i h
      exact final_bound h i
    by_cases l : i<v.2.length
    · exact Nat.le_trans (ahead_bound v i l) (Nat.le_max_left _ _)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
    rw [Clone.run_add,Clone.consume]
    simp only [ahead_eq]
    exact Nat.le_trans (ih _ _) (Nat.le_max_right _ _)

end Rule30.ForwardLoom.Bobbin.Fifo.Clasp
