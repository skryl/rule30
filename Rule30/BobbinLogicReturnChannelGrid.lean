import Rule30.BobbinLogicReturnChannel

/-! A noncommuting pair needs five groups of five histories. At the
first active coordinate one word visits five fibers. Either the two
orders agree, or a second word preserves the fiber but still acts
nontrivially inside it. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Channel
open Action (act rep)
set_option Elab.async false

variable {P : Tape → Prop} {u v s : Tape} {p : Digit}

theorem stable.below (a : stable P u) (e : p+shift u=p) :
    stable (fun s => P (p::s)) (send p u).ones := by
  intro s h
  have z := a _ h
  rw [head,e] at z
  exact z

theorem place (a : stable P u) (e : p+shift u≠p)
    (z : five (fun s => P (p::s))) : grid P := by
  obtain ⟨f,g,k⟩ := z
  refine ⟨fun i j => act (rep u i.val) (p::f j),fun i j => a.many i.val _ (g j),?_⟩
  intro i j l m h
  dsimp only at h
  have d : i=l := by
    obtain ⟨_,b⟩ := first u p (f j) i.val
    obtain ⟨_,c⟩ := first u p (f m) l.val
    rw [b,c] at h
    exact distinct _ _ e _ _ (List.cons.inj h).1
  subst l
  exact ⟨rfl,k _ _ (List.cons.inj (Stack.Countdown.cancel h)).2⟩

theorem inside (a : stable P u) (b : stable P v) (c : P (p::s))
    (h : act (u++v) (p::s)≠act (v++u) (p::s)) :
    five (fun s => P (p::s)) := by
  let x := u++v
  let y := v++u
  let z := rep x 4
  have d : p+shift (x++z)=p :=
    (List.cons.inj ((head _ p s).symm.trans (Action.rep.first x p s))).1
  have f : p+shift (y++z)=p := by
    have e : act x [p]=act y [p] := by
      rw [show x=u++v from rfl,show y=v++u from rfl,Action.append,Action.append,head,head,head,head]
      change [p+shift u+shift v]=[p+shift v+shift u]
      rw [show ∀i j k : Digit,i+j+k=i+k+j by decide]
    have g : act (y++z) [p]=act (x++z) [p] := by
      rw [Action.append y z,Action.append x z,e]
    rw [head,head,d] at g
    exact (List.cons.inj g).1
  have goal (w : Tape) (t : stable P w) (r : p+shift w=p)
      (m : act w (p::s)≠p::s) : five (fun s => P (p::s)) :=
    move (t.below r) c (fun q => m (by rw [head,r,q]))
  have g := (a.join b).many 4
  by_cases l : act (x++z) (p::s)=p::s
  · apply goal _ ((b.join a).join g) f
    intro r
    rw [Action.append] at l r
    exact h (Stack.Countdown.cancel (l.trans r.symm))
  exact goal _ ((a.join b).join g) d l

theorem switch (a : stable P u) (b : stable P v) (c : P s)
    (h : act (u++v) s≠act (v++u) s) : grid P := by
  induction s generalizing P u v with
  | nil => exact False.elim (h rfl)
  | cons p s ih =>
    have z := inside a b c h
    by_cases e : p+shift u=p
    · by_cases f : p+shift v=p
      · have x := ih (a.below e) (b.below f) c (by
          intro g
          rw [Action.append,Action.append] at g
          apply h
          rw [Action.append,Action.append,head,e,head,f,head,f,head,e,g])
        obtain ⟨r,k,m⟩ := x
        exact ⟨fun i j => p::r i j,k,fun i j l q d => m i j l q (List.cons.inj d).2⟩
      exact place b f z
    exact place a e z

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Channel
