import Rule30.BobbinPopsRaw

/-! Every unbounded run has quantitatively distinct tails in its active residue history. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pops
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 600000

open HiddenTile.Ivy.Fifo (Word line tick table takeOne)

variable {w : Word} {t u : Nat} {s : State} {f : Stream} {i j h k m n : Nat}

def Growing (w : Word) :=
  ∀ T L,∃ u,T≤u ∧ L<(line source w u).length

theorem Growing.live (g : Growing w) (t : Nat) : (read w t).ones≠[] := by
  intro b
  obtain ⟨u,h,l⟩ := g (frontier w t) 0
  have a := produced w t
  rw [b] at a
  have empty := blank w (frontier w t) (u-frontier w t) a
  rw [Nat.add_sub_of_le h] at empty
  rw [empty] at l
  exact Nat.lt_irrefl _ l

theorem Growing.active (g : Growing w) (t j : Nat) :
    ∃ u,t+j≤u ∧ read w u=steps (read w t) j := by
  induction j with
  | zero => exact ⟨t,Nat.le_refl _,rfl⟩
  | succ j ih =>
    obtain ⟨u,l,e⟩ := ih
    have d : ∃ r,(read w u).ones.head?=some r := by
      have live := g.live u
      cases s : (read w u).ones with
      | nil => exact False.elim (live s)
      | cons r xs => exact ⟨r,rfl⟩
    obtain ⟨r,h⟩ := d
    obtain ⟨v,a,b,_⟩ := high (f:=fun _ => r) (i:=0) h
    exact ⟨v,by omega,by rw [b,e,steps]⟩

theorem Growing.present (g : Growing w) (t j : Nat) : head (read w t) j≠none := by
  obtain ⟨u,_,h⟩ := g.active t j
  rw [head,←h]
  exact fun e => g.live u (List.head?_eq_none_iff.mp e)

theorem Growing.irregular (g : Growing w) (t n : Nat) (a : 0<n) :
    ¬Repeats (read w t) n ((read w t).ones.length+3*n) := by
  intro e
  obtain ⟨u,b,d⟩ := g (frontier w t) (5*((read w t).ones.length+n))
  have l := e.bound a (u-frontier w t)
  rw [Nat.add_sub_of_le b] at l
  omega

theorem steps.width (s : State) (i : Nat) : (steps s i).ones.length≤s.ones.length+i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [steps,pop]
    cases e : (steps s i).ones with
    | nil => simp [e]
    | cons r xs =>
      rw [e,List.length_cons] at ih
      simp only [List.length_append,pay.exact]
      have := pay.bound r
      omega

theorem Growing.separate (g : Growing w) (t : Nat) (a : i<j) :
    ∃ k,j+k<(read w t).ones.length+3*j ∧
      head (read w t) (i+k)≠head (read w t) (j+k) := by
  obtain ⟨u,_,e⟩ := g.active t i
  apply Classical.byContradiction
  intro f
  apply g.irregular u (j-i) (by omega)
  refine ⟨fun k _ => g.present u k,?_⟩
  intro k l
  have b := steps.width (read w t) i
  rw [e] at l
  have d : head (read w t) (i+k)=head (read w t) (j+k) :=
    Decidable.byContradiction fun y => f ⟨k,by omega,y⟩
  rw [head,head,e,←steps.add,←steps.add,show i+(k+(j-i))=j+k by omega]
  exact d.symm

end Rule30.ForwardLoom.Bobbin.Fifo.Pops
