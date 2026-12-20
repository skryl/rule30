import Rule30.BobbinLogicReturnAnchorKey

/-! A returning controller may also emit a specified prefix. The
backward queue at its first anchor only has to reach that prefix.
The rest of the word still follows the exact return graph. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Anchor
open Action (act below)
open Drift (Sends)
set_option Elab.async false
variable {a b c d s t u v w x y z : Tape}

inductive Retreat : Tape → Tape → Tape → Tape → Tape → Prop
| done (s a) : Retreat s a s a []
| step {i : Digit} {s t u x y b w} : Sends t [i] s y →
    Retreat t (x++y.reverse) u b w → Retreat s (i::x) u b (w++[i])

theorem Retreat.sound (h : Retreat s a t b w) :
    ∃v,Sends t w s v ∧ v++a.reverse=b.reverse++w := by
  induction h with
  | done => exact ⟨_,Sends.empty _,by simp⟩
  | step h _ ih =>
    obtain ⟨v,g,e⟩ := ih
    refine ⟨_,g.join h,?_⟩
    rw [List.reverse_append,List.reverse_reverse,←List.append_assoc] at e
    rw [List.reverse_cons,←List.append_assoc,e,List.append_assoc]

theorem Retreat.join (h : Retreat s a t b w) (g : Retreat t b u c v) :
    Retreat s a u c (v++w) := by
  induction h with
  | done => rw [List.append_nil];exact g
  | step e _ ih => rw [←List.append_assoc];exact .step e (ih g)

def Emit (s w t a : Tape) :=
  ∃i : Digit,∃l r x y u v q,w=l++i::r ∧ Retreat u x.reverse s a.reverse l ∧
    Sends u [i] v (x++i::y) ∧ Sends v r t q ∧ y++q=r

theorem Emit.sound (h : Emit s w t a) : Sends s w t (a++w) := by
  obtain ⟨i,l,r,x,y,u,v,q,rfl,f,g,k,e⟩ := h
  obtain ⟨p,b,d⟩ := f.sound
  rw [List.reverse_reverse,List.reverse_reverse] at d
  have c := b.join (g.join k)
  rw [List.append_assoc,List.singleton_append,List.cons_append,e,←List.append_assoc,d,
      List.append_assoc] at c
  exact c

theorem emit (h : Sends s w t (a++w)) (g : w≠[]) : Emit s w t a := by
  induction w generalizing s a with
  | nil => contradiction
  | cons d w ih =>
    obtain ⟨m,z,b,e,f,k⟩ := split (a:=[d]) (b:=w) h
    have next (c : Tape) (l : a=z++c) (j : b=c++d::w) : Emit s (d::w) t a := by
      rw [j,←List.singleton_append,←List.append_assoc] at f
      have n : w≠[] := by
        intro r
        have eq := f.2
        rw [r,(Sends.empty _).2] at eq
        simp at eq
      obtain ⟨i,ll,r,x,y,u,v,q,hh,o,ki,kr,rr⟩ := ih f n
      refine ⟨i,d::ll,r,x,y,u,v,q,?_,?_,ki,kr,rr⟩
      · rw [hh];rfl
      rw [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append] at o
      rw [l,List.reverse_append]
      exact o.join (.step e (.done _ _))
    rcases List.append_eq_append_iff.mp k with ⟨c,l,j⟩|⟨c,l,j⟩
    · exact next c l j
    rcases c with _|⟨i,c⟩
    · rw [List.append_nil] at l
      exact next [] (by simp [l]) j.symm
    simp only [List.cons_append,List.cons.injEq] at j
    rw [←j.1] at l
    rw [l] at e
    exact ⟨d,[],w,a,c,s,m,b,rfl,.done _ _,e,f,j.2.symm⟩

/-- One marked letter, a prescribed stopping state on the left,
and an ordinary return path after the forced part on the right. -/
theorem issued (g : a≠[]) :
    Sends s w t (a++w) ↔
      ∃i : Digit,∃l r x y u v z b,w=l++i::(r++b) ∧
        Retreat u x.reverse s a.reverse l ∧ Sends u [i] v (x++i::y) ∧
        East v y z r ∧ Path z b t := by
  constructor
  · intro h
    have n : w≠[] := by
      intro e
      have eq := h.2
      rw [e,(Sends.empty _).2,List.append_nil] at eq
      exact g eq.symm
    obtain ⟨i,l,r,x,y,u,v,q,e,f,k,j,c⟩ := emit h n
    obtain ⟨z,d,b,m,o,p⟩ := incoming.mp ⟨q,j,c⟩
    exact ⟨i,l,d,x,y,u,v,z,b,by rw [e,m],f,k,o,p⟩
  rintro ⟨i,l,d,x,y,u,v,z,b,e,f,k,o,p⟩
  obtain ⟨q,j,c⟩ := incoming.mpr ⟨z,d,b,rfl,o,p⟩
  exact Emit.sound ⟨i,l,d++b,x,y,u,v,q,e,f,k,j,c⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Anchor
