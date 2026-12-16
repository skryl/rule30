import Rule30.ForwardLoomBobbinClaspLeft
import Rule30.ForwardLoomBobbinClaspRight
import Rule30.ForwardLoomBobbinClaspTests

/-! At every pivot, the upper bound from the right is at most
the lower bound from the left. Induction on the input length
makes this a condition on both actual output fringes. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Clasp
open Action (act below)
open Spool (pulse)
set_option Elab.async false

theorem split_ok (r : Digit) (p q a x y : Tape)
    (h : splits r p q a (x++r::y)=true) : edge (p,a++x) (q,y)=true := by
  induction x generalizing a with
  | nil =>
    rw [List.nil_append,splits,Bool.and_eq_true] at h
    rw [List.append_nil]
    have b := h.1
    simp only [bne_self_eq_false,Bool.false_or] at b
    exact b
  | cons c x ih =>
    rw [List.cons_append,splits,Bool.and_eq_true] at h
    have z := ih _ h.2
    rw [List.append_assoc,List.singleton_append] at z
    exact z

variable {s w x y : Tape}

theorem pivot (l : s.length=4) (r : Digit) (e : below [r] s=x++r::y) :
    upper 59 (act [r] s,y)≤lower 53 (s,x) := by
  have d : ∀q : Digit,q ∈ ([0,1,2,3,4] : Tape) := by decide
  have a := List.all_eq_true.mp (profiles s l) r (d r)
  simp only [Clone.arc_eq,e] at a
  have h := split_ok r s (act [r] s) [] x y a
  rw [edge] at h
  simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,List.nil_append] at h
  exact h.elim (fun f=>by rw [f];exact Nat.zero_le _) id

theorem join (e : below w pulse=x++w++y) (i : Nat) :
    grade (Clone.run (act w pulse,y) i)≤capacity x := by
  generalize d : w.length=n
  induction n using Nat.strongRecOn generalizing w y i with
  | ind n ih =>
    cases n with
    | zero =>
      have b := List.eq_nil_of_length_eq_zero d
      rw [b,Clone.empty,List.append_nil] at e
      obtain ⟨f,g⟩ := List.append_eq_nil_iff.mp e.symm
      rw [b,Action.none,f,g]
      have a : Clone.run (pulse,[]) i=(pulse,[]) := by
        clear d e
        induction i with
        | zero => rfl
        | succ i k => rw [Clone.run,k];rfl
      rw [a];decide
    | succ n =>
      obtain ⟨v,r,rfl,u⟩ := Action.split d
      rw [Action.append]
      rw [below.product,←List.append_assoc x,List.append_assoc (x++v),
        List.singleton_append] at e
      have short (t : Tape) (a : x++v=below v pulse++t)
          (g : below [r] (act v pulse)=t++r::y) :
          grade (Clone.run (act [r] (act v pulse),y) i)≤capacity x := by
        have b : Earlier x v := by
          intro z h f
          have k := ih z.length (by omega) (w:=z) (y:=[]) (i:=0)
            (by rw [f,List.append_nil]) rfl
          rw [Clone.run,grade] at k
          simp only [beq_self_eq_true,if_true] at k
          exact k
        have l : (act v pulse).length=4 := by rw [Action.length];rfl
        exact Nat.le_trans (upper_bound _ 59 _)
          (Nat.le_trans (pivot l r g) (lower_bound _ _ _ a b _))
      rcases List.append_eq_append_iff.mp e with ⟨t,a,g⟩|⟨t,a,g⟩
      · exact short t a g
      cases t with
      | nil =>
        rw [List.nil_append] at g
        exact short [] (by simpa using a.symm) g.symm
      | cons c t =>
        rw [List.cons_append,List.cons.injEq] at g
        have b := ih n (by omega) (i:=1+i) a u
        rw [Clone.run_add,show Clone.run (act v pulse,c::t) 1=
          Clone.step (act v pulse,c::t) from rfl,Clone.step_eq] at b
        rw [g.2,g.1]
        exact b

end Rule30.ForwardLoom.Bobbin.Fifo.Clasp
