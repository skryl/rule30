import Rule30.ForwardLoomBobbinSealJudge
import Rule30.ForwardLoomBobbinSealTests

/-! Transfer the directed color relation through arbitrary prefixes.
A positive surplus advances as in Clone. A negative surplus is
resolved by a backwards bridge to a shorter balanced prefix. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Seal
open Action (act below)
open Clone (Node Ready gen)
set_option Elab.async false

theorem split_ok (r : Digit) (p q a x y : Tape)
    (h : splits r p q a (x++r::y)=true) :
    Bridge (p,a++x) (gen (q,y) 58) := by
  induction x generalizing a with
  | nil =>
    rw [List.nil_append,splits,Bool.and_eq_true] at h
    rw [List.append_nil]
    have b := h.1
    simp only [bne_self_eq_false,Bool.false_or] at b
    exact right_ok b
  | cons c x ih =>
    rw [List.cons_append,splits,Bool.and_eq_true] at h
    have z := ih _ h.2
    rw [List.append_assoc,List.singleton_append] at z
    exact z

variable {s x y w : Tape}

theorem pivot (l : s.length≤4) (r : Digit) (e : below [r] s=x++r::y) :
    Bridge (s,x) (gen (act [r] s,y) 58) := by
  have d : ∀q : Digit,q ∈ ([0,1,2,3,4] : Tape) := by decide
  have a := List.all_eq_true.mp (profiles s l) r (d r)
  simp only [Clone.arc_eq,e] at a
  exact split_ok _ _ _ [] _ _ a

theorem stays (s : Tape) (n : Nat) : gen (s,[]) n=(s,[]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gen,Clone.advance]
    simp only [Clone.arc_eq,Action.none,Clone.empty]
    exact ih

theorem painting (l : s.length≤4) (e : below w s=w++y) :
    Verdict s (gen (act w s,y) 58) := by
  generalize d : w.length=n
  induction n using Nat.strongRecOn generalizing w y with
  | ind n ih =>
    cases n with
    | zero =>
      have b := List.eq_nil_of_length_eq_zero d
      rw [b,Clone.empty,List.nil_append] at e
      rw [b,←e,Action.none,stays]
      exact ⟨fits.self _,fun h=>False.elim (h rfl)⟩
    | succ n =>
      obtain ⟨v,r,rfl,u⟩ := Action.split d
      rw [Action.append]
      rw [below.product,List.append_assoc,List.singleton_append] at e
      have short (t : Tape) (a : v=below v s++t)
          (g : below [r] (act v s)=t++r::y) :
          Verdict s (gen (act [r] (act v s),y) 58) := by
        have z := pivot (s:=act v s) (by rw [Action.length];exact l) r g
        obtain ⟨x,b,k,f⟩ := z s v rfl a
        have j := ih x.length (by omega) (w:=x) (y:=[]) (by rw [k,List.append_nil]) rfl
        rw [stays] at j
        exact ⟨fits.chain j.1 f.1,f.2⟩
      rcases List.append_eq_append_iff.mp e with ⟨t,a,g⟩|⟨t,a,g⟩
      · exact short t a g
      cases t with
      | nil =>
        rw [List.nil_append] at g
        exact short [] (by simpa using a.symm) g.symm
      | cons c t =>
        rw [List.cons_append,List.cons.injEq] at g
        have b := ih n (by omega) a u
        obtain ⟨i,m⟩ := gen_step (act v s,c::t) 58
        have f := b.run (Clone.crossing l a) i
        rw [←m,Clone.step_eq] at f
        rw [g.2,g.1]
        exact f

end Rule30.ForwardLoom.Bobbin.Fifo.Seal
