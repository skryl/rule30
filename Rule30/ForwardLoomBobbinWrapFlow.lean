import Rule30.ForwardLoomBobbinWrapGuard
import Rule30.ForwardLoomBobbinWrapTests

/-! An occurrence of the whole input anywhere inside its descendants
induces a right surplus. Such a surplus never disappears in one
phase-preserving generation. Five consecutive fours are possible only by
the trivial identity on a string of ones. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Wrap
open Action (act below)
open Clone (Node)
set_option Elab.async false

theorem split_ok (r : Digit) (p q a x y : Tape)
    (h : splits r p q a (x++r::y)=true) : check r p (a++x) q y=true := by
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

variable {s x y w : Tape}

theorem pivot (l : s.length≤4) (r : Digit) (e : below [r] s=x++r::y) :
    (s=four ∧ r=1 ∧ x=[] ∧ act [r] s=four ∧ y=[]) ∨ Guard (act [r] s,y) := by
  have d : ∀q : Digit,q ∈ ([0,1,2,3,4] : Tape) := by decide
  have a := List.all_eq_true.mp (profiles s l) r (d r)
  simp only [Clone.arc_eq,e] at a
  have b := split_ok r s (act [r] s) [] x y a
  rw [check,Bool.or_eq_true] at b
  rcases b with b|b
  · simp only [Bool.and_eq_true,beq_iff_eq,List.nil_append] at b
    exact Or.inl ⟨b.1.1.1.1,b.1.1.1.2,b.1.1.2,b.1.2,b.2⟩
  exact Or.inr (monitor_ok b)

def Only (s x w y : Tape) :=
  s=four ∧ x=[] ∧ w.all (fun r=>r==1)=true ∧ y=[]

theorem safe_nil (s : Tape) : Safe (s,[]) :=
  fun n=>((stable_nil s).run n).2.fresh

theorem law (l : s.length≤4) (e : below w s=x++w++y) :
    Safe (act w s,y) ∧ (Away (act w s,y) ∨ Only s x w y) := by
  generalize d : w.length=n
  induction n generalizing w y with
  | zero =>
    have b := List.eq_nil_of_length_eq_zero d
    rw [b,Clone.empty,List.append_nil] at e
    obtain ⟨u,v⟩ := List.append_eq_nil_iff.mp e.symm
    rw [b,v,Action.none]
    refine ⟨safe_nil _,?_⟩
    by_cases k : s=four
    · exact Or.inr ⟨k,u,rfl,rfl⟩
    exact Or.inl ((stable_nil s).guard k).2
  | succ n ih =>
    obtain ⟨v,r,rfl,u⟩ := Action.split d
    rw [Action.append]
    rw [below.product,←List.append_assoc x,List.append_assoc (x++v),List.singleton_append] at e
    have short (t : Tape) (a : x++v=below v s++t)
        (g : below [r] (act v s)=t++r::y) :
        Safe (act [r] (act v s),y) ∧
          (Away (act [r] (act v s),y) ∨ Only s x (v++[r]) y) := by
      rcases pivot (s:=act v s) (by rw [Action.length];exact l) r g with b|b
      · obtain ⟨j,rfl,rfl,_,rfl⟩ := b
        rw [List.append_nil] at a
        have f := ih (y:=[]) (by rw [a,List.append_nil]) u
        obtain ⟨z,h,k,_⟩ := f.2.resolve_left (fun z=>z 0 j rfl)
        exact ⟨safe_nil _,Or.inr ⟨z,h,by rw [List.all_append,k];rfl,rfl⟩⟩
      exact ⟨b.1,Or.inl b.2⟩
    rcases List.append_eq_append_iff.mp e with ⟨t,a,g⟩|⟨t,a,g⟩
    · exact short t a g
    cases t with
    | nil =>
      rw [List.nil_append] at g
      exact short [] (by simpa using a.symm) g.symm
    | cons c t =>
      rw [List.cons_append,List.cons.injEq] at g
      obtain ⟨j,f⟩ := ih a u
      have z := (f.resolve_right (fun k=>by have := k.2.2.2;contradiction)).more
      have k := j.more
      rw [Clone.step_eq] at z k
      rw [g.2,g.1]
      exact ⟨k,Or.inl z⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Wrap
