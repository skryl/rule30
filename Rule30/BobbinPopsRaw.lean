import Rule30.BobbinPopsFront

/-! The reusable binary queue returns once the initial bits have been consumed. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pops
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 600000

open HiddenTile.Ivy.Fifo (Word line tick table takeOne)

variable {w : Word} {t u : Nat} {s : State} {f : Stream} {i j h k m n : Nat}

def BinaryCycle (w : Word) (u D : Nat) :=
  ∀ j,phase (u+(j+D))=phase (u+j) ∧
    line source w (u+(j+D))=line source w (u+j)

theorem BinaryCycle.start (e : phase (u+n)=phase u)
    (a : line source w (u+n)=line source w u) : BinaryCycle w u n := by
  intro j
  induction j with
  | zero => rwa [Nat.zero_add,Nat.add_zero,show phase (u+n)=phase u from e,
      and_iff_right rfl]
  | succ j ih =>
    rw [show u+(j+1+n)=u+(j+n)+1 by omega,show u+(j+1)=u+j+1 by omega]
    rw [phase.add,phase.add,ih.1,tick,tick,ih.2,
      show table source (u+(j+n))=birth (phase (u+(j+n))) from rfl,ih.1]
    exact ⟨rfl,rfl⟩

theorem Streamed.binary (g : Streamed (read w t) f ((read w t).ones.length+3*n))
    (p : Period f n) (a : 0<n) : BinaryCycle w (frontier w t) (span f n) := by
  obtain ⟨u,_,e,d⟩ := (g.short (k:=n) (by omega)).command
  rw [g.returned p a] at e
  apply BinaryCycle.start
  · rw [←d,frontier.phaseAt,frontier.phaseAt,e]
  rw [←d,frontier,frontier,produced,produced,e]

theorem Repeats.binary (g : Repeats (read w t) n ((read w t).ones.length+3*n))
    (a : 0<n) : ∃ D,n≤D ∧ D≤5*n ∧ BinaryCycle w (frontier w t) D := by
  let f := sample (read w t) n
  exact ⟨span f n,(span.bounds f n).1,(span.bounds f n).2,
    (g.stream a).binary (sample.period _ _) a⟩

theorem frontier.mono (w : Word) (l : t≤u) : frontier w t≤frontier w u := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    refine Nat.le_trans ih ?_
    rw [Nat.add_succ,frontier,frontier,tick]
    cases line source w (t+k) with
    | nil => simp [takeOne]
    | cons b xs =>
      cases b <;> simp [takeOne] <;> omega

theorem BinaryCycle.bound (g : BinaryCycle w u n) (a : 0<n) (j : Nat) :
    (line source w (u+j)).length≤(line source w u).length+n := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases d : n≤j
    · have e := (g (j-n)).2
      rw [Nat.sub_add_cancel d] at e
      rw [e]
      exact ih _ (by omega)
    have m := frontier.mono w (show u+j≤u+n by omega)
    have e := (g 0).2
    rw [Nat.zero_add,Nat.add_zero] at e
    rw [frontier,frontier,e] at m
    omega

theorem children.bound (xs : Tape) : (children xs).length≤5*xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons r xs ih =>
    change (birth r++children xs).length≤_
    rw [List.length_append,List.length_cons]
    have := (show ∀ r : Digit,(birth r).length≤5 by decide +kernel) r
    omega

theorem Repeats.bound (g : Repeats (read w t) n ((read w t).ones.length+3*n))
    (a : 0<n) (j : Nat) :
    (line source w (frontier w t+j)).length≤5*((read w t).ones.length+n) := by
  obtain ⟨D,l,h,b⟩ := g.binary a
  have m := b.bound (by omega) j
  have w' : line source w (frontier w t)=children (read w t).ones := produced w t
  rw [w'] at m
  have u := children.bound (read w t).ones
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Pops
