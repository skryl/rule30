import Rule30.BobbinLogicReturnAnchor

/-! Exact regeneration is a labelled path problem on phase histories.
Each arc comes from one marked copy of one letter at one history. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Anchor
open Action (act below)
open Drift (Sends)
set_option Elab.async false

variable {a b c x y z r s t u v w : Tape}

def Arc (s w t : Tape) :=
  ∃i : Digit,∃a b l r x y,Sends x [i] y (a++i::b) ∧ West x a.reverse s l ∧
    East y b t r ∧ w=l++i::r

theorem Arc.sound (h : Arc s w t) : Sends s w t w := by
  obtain ⟨i,a,b,l,r,x,y,k,m,n,rfl⟩ := h
  obtain ⟨p,e,g⟩ := m.sound
  obtain ⟨q,f,j⟩ := n.sound
  rw [List.reverse_reverse] at g
  have c := e.join (k.join f)
  rw [List.append_assoc,List.singleton_append,List.cons_append,j,←List.append_assoc,g] at c
  exact c

inductive Path : Tape → Tape → Tape → Prop
| nil (s) : Path s [] s
| cons {s w t v u} : Arc s w t → Path t v u → Path s (w++v) u

theorem Path.sound (h : Path s a t) : Sends s a t a := by
  induction h with
  | nil => exact Sends.empty _
  | cons e _ ih => exact e.sound.join ih

theorem Path.join (h : Path s a t) (g : Path t b u) : Path s (a++b) u := by
  induction h with
  | nil => exact g
  | cons e _ ih => rw [List.append_assoc];exact .cons e (ih g)

/-- Scan until a descendant lands on the index of its own parent.
The parameter a is the output still owed before the current word. -/
theorem find (h : Sends s w t (a++w)) (g : w≠[]) :
    ∃i : Digit,∃l r u v p q x y,w=l++i::r ∧ Sends s l u p ∧ p++x=a++l ∧
      Sends u [i] v (x++i::y) ∧ Sends v r t q ∧ y++q=r := by
  induction w generalizing s a with
  | nil => contradiction
  | cons d w ih =>
    obtain ⟨m,z,b,e,f,k⟩ := split (a:=[d]) (b:=w) h
    have next (c : Tape) (l : a=z++c) (j : b=c++d::w) :
        ∃i : Digit,∃l r u v p q x y,d::w=l++i::r ∧ Sends s l u p ∧ p++x=a++l ∧
          Sends u [i] v (x++i::y) ∧ Sends v r t q ∧ y++q=r := by
      rw [j,←List.singleton_append,←List.append_assoc] at f
      have n : w≠[] := by
        intro r
        have eq := f.2
        rw [r,(Sends.empty _).2] at eq
        simp at eq
      obtain ⟨i,ll,r,u,v,p,q,x,y,hh,o,oo,ki,kr,rr⟩ := ih f n
      refine ⟨i,d::ll,r,u,v,z++p,q,x,y,?_,e.join o,?_,ki,kr,rr⟩
      · rw [hh];rfl
      rw [List.append_assoc,oo,l]
      simp only [List.append_assoc,List.singleton_append]
    rcases List.append_eq_append_iff.mp k with ⟨c,l,j⟩|⟨c,l,j⟩
    · exact next c l j
    rcases c with _|⟨i,c⟩
    · rw [List.append_nil] at l
      exact next [] (by simp [l]) j.symm
    simp only [List.cons_append,List.cons.injEq] at j
    rw [←j.1] at l
    rw [l] at e
    exact ⟨d,[],w,s,m,[],b,a,c,rfl,Sends.empty _,by simp,e,f,j.2.symm⟩

theorem decompose {s w t : Tape} (h : Sends s w t w) : Path s w t := by
  by_cases n : w=[]
  · subst w
    have e := h.1
    rw [Action.none] at e
    subst t
    exact .nil _
  obtain ⟨i,l,r,x,y,p,q,a,b,z,m,u,k,j,v⟩ := find (a:=[]) h n
  rw [List.nil_append] at u
  obtain ⟨s',l₁,l₂,e,o,f⟩ :=
    West.extract m (a:=a.reverse) (by rw [List.reverse_reverse];exact u)
  obtain ⟨t',r₁,r₂,d,g,b'⟩ := East.extract j v
  have arc : Arc s' (l₂++i::r₁) t' := ⟨i,a,b,l₂,r₁,x,y,k,f,g,rfl⟩
  have v₁ := decompose o
  have v₂ := decompose b'
  have c := v₁.join (.cons arc v₂)
  rw [z,e,d]
  simp only [List.append_assoc,List.cons_append] at c ⊢
  exact c
termination_by w.length
decreasing_by all_goals rw [z,e,d];simp only [List.length_append,List.length_cons];omega

theorem exact : Sends s w t w ↔ Path s w t := ⟨decompose,Path.sound⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Anchor
