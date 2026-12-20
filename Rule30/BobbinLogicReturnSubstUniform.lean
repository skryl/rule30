import Rule30.BobbinLogicReturnSubstReach

/-! A decoder that works on every word need not return its entering
phases. Even with that freedom it must give the same output on each
individual letter from all of its reachable phase histories, whenever
the two input words have independent counts modulo five. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst
open Action (act below)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
open scoped Classical

def Decoder (s a b : Tape) (u v : Word) :=
  ∀w,below (expand a b (replace u v w)) s=expand a b w

variable {a b p q s t : Tape} {u v : Word} {i : Bool}

theorem Decoder.atReach (e : Decoder s a b u v) (r : Reach a b u v s t) :
    Decoder t a b u v := by
  obtain ⟨j,rfl⟩ := r
  intro w
  have z := e (j ++ w)
  rw [replace.append,append,below.product,e j,append] at z
  exact List.append_cancel_left z

def pick (d : Bool) (p q : Tape) := if d then q else p

noncomputable def cost (a b : Tape) (u v : Word) (s : Tape) (d : Bool) : Weight Nat := by
  classical
  exact fun p q i => if Reach a b u v s p ∧ Reach a b u v s q then
    (below (letter a b i) (pick d p q)).length else 0

theorem cost.sum (h : Separates u v) (a b s p q : Tape) (d : Bool) (w : Word) :
    total a b (cost a b u v s d) p q w=
      (if Reach a b u v s p ∧ Reach a b u v s q then
         (below (expand a b w) (pick d p q)).length else 0) := by
  classical
  induction w generalizing p q with
  | nil =>
    have k (x : Tape) : below [] x=[] := by
      induction x with
      | nil => rfl
      | cons j t ih => exact ih
    simp [total,expand,k]
  | cons i w ih =>
    have g (i : Bool) (p q : Tape) :
        pick d (act (letter a b i) p) (act (letter a b i) q)=act (letter a b i) (pick d p q) := by
      cases d <;> rfl
    rw [total,ih,g,cons,below.product,List.length_append]
    by_cases e : Reach a b u v s p ∧ Reach a b u v s q
    · simp only [cost,Reach.letter h,e,and_self,if_true,if_pos]
    simp only [cost,Reach.letter h,e,if_false,if_neg,Nat.zero_add]

theorem Decoder.costs (h : Separates u v) (e : Decoder s a b u v) (n m : Nat) :
    Agreement a b u v n m (cost a b u v s false) (cost a b u v s true) := by
  classical
  intro p q _ _
  have z (i : Bool) :
      total a b (cost a b u v s false) p q (replace u v [i])=
        total a b (cost a b u v s true) p q (replace u v [i]) := by
    rw [cost.sum h,cost.sum h]
    by_cases j : Reach a b u v s p ∧ Reach a b u v s q
    · rw [if_pos j,if_pos j,show pick false p q=p from rfl,show pick true p q=q from rfl,
        e.atReach j.1,e.atReach j.2]
    rw [if_neg j,if_neg j]
  have t := z false
  have r := z true
  rw [replace.one] at t r
  exact ⟨t,r⟩

theorem uniformLength (h : Separates u v) (e : Decoder s a b u v)
    (j : Reach a b u v s p) (k : Reach a b u v s q) (i : Bool) :
    (below (letter a b i) p).length=(below (letter a b i) q).length := by
  have y := equalWeight h (e.costs h p.length q.length) (p:=p) (q:=q) rfl rfl i
  simp only [cost,j,k,and_self,if_true] at y
  exact y

theorem sameLength (h : Separates u v) (e : Decoder s a b u v)
    (j : Reach a b u v s p) (k : Reach a b u v s q) (w : Word) :
    (below (expand a b w) p).length=(below (expand a b w) q).length := by
  induction w generalizing p q with
  | nil =>
    have z (x : Tape) : below [] x=[] := by
      induction x with
      | nil => rfl
      | cons i x ih => exact ih
    simp [expand,z]
  | cons i w ih =>
    rw [cons,below.product,below.product,List.length_append,List.length_append,
      uniformLength h e j k,ih ((Reach.letter h _ _ _ _ _).mpr j)
        ((Reach.letter h _ _ _ _ _).mpr k)]

theorem occurrence (h : Separates u v) (i : Bool) :
    ∃j x y,replace u v [j]=x ++ i::y := by
  have hit : i ∈ u ∨ i ∈ v := by
    apply Classical.byContradiction
    intro n
    have l := List.count_eq_zero.mpr (fun x : i ∈ u => n (.inl x))
    have r := List.count_eq_zero.mpr (fun x : i ∈ v => n (.inr x))
    have zero (x : Digit) : x*0=0 := by decide +revert
    cases i
    · have d := h 1 0 (by rw [degree,l,zero];rfl) (by rw [degree,r,zero];rfl)
      exact (show (1 : Digit)≠0 by decide) d.1
    have d := h 0 1 (by rw [degree,l,zero];rfl) (by rw [degree,r,zero];rfl)
    exact (show (1 : Digit)≠0 by decide) d.2
  rcases hit with l|r
  · exact ⟨false,by rw [replace.one];exact List.append_of_mem l⟩
  exact ⟨true,by rw [replace.one];exact List.append_of_mem r⟩

theorem uniform (h : Separates u v) (e : Decoder s a b u v)
    (j : Reach a b u v s p) (k : Reach a b u v s q) (i : Bool) :
    below (letter a b i) p=below (letter a b i) q := by
  obtain ⟨d,x,y,c⟩ := occurrence h i
  obtain ⟨p',j',l⟩ := j.previous h x
  obtain ⟨q',k',r⟩ := k.previous h x
  have z := (e.atReach j' [d]).trans (e.atReach k' [d]).symm
  rw [c,append,below.product,below.product,l,r] at z
  have f := List.append_inj_right z (sameLength h e j' k' x)
  rw [cons,below.product,below.product] at f
  exact List.append_inj_left f (uniformLength h e j k i)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst
