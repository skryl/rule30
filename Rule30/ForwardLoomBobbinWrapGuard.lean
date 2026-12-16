import Rule30.ForwardLoomBobbinWrapTrail

/-! The first two generations witness every possible extinction
during the current generation. This permits a short explicit scan
at the end of a draining trajectory. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Wrap
open Action (act below)
open Clone (Node)
set_option Elab.async false

variable {v : Node} {n : Nat}

theorem early (h : (Clone.advance (Clone.advance v)).2≠[]) (i : Nat)
    (l : i<v.2.length) : fresh (Clone.run v i)=true := by
  obtain ⟨s,w⟩ := v
  have d : ∃ x y : Tape, w=x++y ∧ x.length=i :=
    ⟨w.take i,w.drop i,(List.take_append_drop i w).symm,
      by rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt l)]⟩
  obtain ⟨x,y,rfl,d⟩ := d
  rw [←d,Clone.eaten,fresh,Bool.or_eq_true,bne_iff_ne]
  right
  intro b
  rw [Clone.advance,Clone.arc_eq] at b
  have k : below (y++below x s) (act x s)=[] := congrArg Prod.snd b
  rw [below.product,List.append_eq_nil_iff] at k
  simp only [Clone.advance,Clone.arc_eq] at h
  rw [Action.append,below.product x y,k.1,List.append_nil,k.2] at h
  contradiction

theorem span_ok (h : span n v=true) (i : Nat) (l : i<n) :
    fresh (Clone.run v i)=true := by
  induction n generalizing v i with
  | zero => omega
  | succ n ih =>
    rw [span,Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      rw [Nat.add_comm,Clone.run_add]
      exact ih h.2 _ (by omega)

theorem Guard.prev (h : Guard (Clone.advance v)) (f : (visit v).1=true)
    (c : (Clone.advance (Clone.advance v)).2≠[] ∨ span v.2.length v=true) :
    Guard v := by
  constructor
  · intro i
    by_cases l : i<v.2.length
    · exact c.elim (fun a=>early a i l) (fun b=>span_ok b i l)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
    rw [Clone.run_add,Clone.consume]
    exact h.1 _
  intro i
  by_cases l : i<v.2.length
  · exact visit_ok f i l
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  rw [Clone.run_add,Clone.consume]
  exact h.2 _

theorem monitor_ok (h : monitor n v=true) : Guard v := by
  induction n generalizing v with
  | zero =>
    rw [monitor,Bool.and_eq_true,bne_iff_ne] at h
    exact (stable_of_frozen h.1).guard h.2
  | succ n ih =>
    rw [monitor] at h
    split at h
    · rename_i e
      rw [bne_iff_ne] at h
      exact (stable_of_frozen e).guard h
    simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,visit_eq] at h
    exact (ih h.2.2).prev h.1 h.2.1

end Rule30.ForwardLoom.Bobbin.Fifo.Wrap
