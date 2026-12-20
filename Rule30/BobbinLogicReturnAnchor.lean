import Rule30.BobbinLogicReturnCountdown

/-! An exact return word must contain a letter among its own descendants.
Once this letter and the entering history at it are chosen, its two
adjacent pieces are forced by ordinary queue expansion. Some expansions
need not terminate. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Anchor
open Action (act below)
open Drift (Sends)
set_option Elab.async false

variable {a b c d e x y z r s t u v w : Tape}

theorem split (h : Sends s (a++b) t c) :
    ∃u x y,Sends s a u x ∧ Sends u b t y ∧ x++y=c :=
  ⟨act a s,below a s,below b (act a s),⟨rfl,rfl⟩,⟨(Action.append _ _ _).symm.trans h.1,
    rfl⟩,(Action.below.product _ _ _).symm.trans h.2⟩

/-- Start at the anchor's right edge. Read the pending letters in order.
The queue gains the descendants at the back. -/
inductive East : Tape → Tape → Tape → Tape → Prop
| done (s) : East s [] s []
| step {i : Digit} {s t u x y w} : Sends s [i] t y → East t (x++y) u w →
    East s (i::x) u (i::w)

/-- At the left edge, use the reversed pending queue and undo each
letter's action on the supplied phases. -/
inductive West : Tape → Tape → Tape → Tape → Prop
| done (s) : West s [] s []
| step {i : Digit} {s t u x y w} : Sends t [i] s y → West t (x++y.reverse) u w →
    West s (i::x) u (w++[i])

theorem East.unique (h : East s a t w) (g : East s a u v) : t=u ∧ w=v := by
  induction h generalizing u v with
  | done => cases g;exact ⟨rfl,rfl⟩
  | step h e ih =>
    cases g with
    | step g f =>
      cases h.1.symm.trans g.1
      cases h.2.symm.trans g.2
      obtain ⟨rfl,rfl⟩ := ih f
      exact ⟨rfl,rfl⟩

theorem West.unique (h : West s a t w) (g : West s a u v) : t=u ∧ w=v := by
  induction h generalizing u v with
  | done => cases g;exact ⟨rfl,rfl⟩
  | step h e ih =>
    cases g with
    | step g f =>
      cases Stack.Countdown.cancel (h.1.trans g.1.symm)
      cases h.2.symm.trans g.2
      obtain ⟨rfl,rfl⟩ := ih f
      exact ⟨rfl,rfl⟩

theorem East.sound (h : East s a t w) : ∃v,Sends s w t v ∧ a++v=w := by
  induction h with
  | done => exact ⟨_,Sends.empty _,rfl⟩
  | step h _ ih =>
    obtain ⟨v,g,e⟩ := ih
    refine ⟨_,h.join g,?_⟩
    simp only [List.cons_append,←List.append_assoc,e]

theorem West.sound (h : West s a t w) : ∃v,Sends t w s v ∧ v++a.reverse=w := by
  induction h with
  | done => exact ⟨_,Sends.empty _,rfl⟩
  | step h _ ih =>
    obtain ⟨v,g,e⟩ := ih
    refine ⟨_,g.join h,?_⟩
    rw [List.reverse_append,List.reverse_reverse,←List.append_assoc] at e
    rw [List.reverse_cons,←List.append_assoc,e]

/-- If some word satisfies the queue equation, the forced part must
finish. Any remaining letters make an exact return on their own. -/
theorem East.extract {s w t v a : Tape} (h : Sends s w t v) (e : a++v=w) :
    ∃u x y,w=x++y ∧ East s a u x ∧ Sends u y t y := by
  cases a with
  | nil =>
    rw [List.nil_append] at e
    subst v
    exact ⟨s,[],w,rfl,.done s,h⟩
  | cons i a =>
    have hw : w=[i]++(a++v) := e.symm
    rw [hw] at h
    obtain ⟨u,x,y,g,k,rfl⟩ := split h
    have e' : a++x++y=a++(x++y) := List.append_assoc _ _ _
    obtain ⟨z,b,c,l,m,n⟩ := East.extract k e'
    refine ⟨z,i::b,c,?_,.step g m,n⟩
    rw [hw,l];rfl
termination_by w.length
decreasing_by rw [hw,List.length_append];simp

theorem West.extract {s w t v a : Tape} (h : Sends s w t v) (e : v++a.reverse=w) :
    ∃u x y,w=x++y ∧ Sends s x u x ∧ West t a u y := by
  cases a with
  | nil =>
    simp only [List.reverse_nil,List.append_nil] at e
    subst v
    exact ⟨t,w,[],(List.append_nil _).symm,h,.done t⟩
  | cons i a =>
    have hw : w=(v++a.reverse)++[i] := by rw [←e,List.reverse_cons,List.append_assoc]
    rw [hw] at h
    obtain ⟨u,x,y,g,k,rfl⟩ := split h
    have e' : x++(a++y.reverse).reverse=x++y++a.reverse := by
      rw [List.reverse_append,List.reverse_reverse,List.append_assoc]
    obtain ⟨z,b,c,l,m,n⟩ := West.extract g e'
    refine ⟨z,b,c++[i],?_,m,.step k n⟩
    rw [hw,l,List.append_assoc]
termination_by w.length
decreasing_by rw [hw,List.length_append];simp;omega

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Anchor
