import Rule30.BobbinLogicTailPrimeEpochSwitchLink

/-!
At the first difference at or beyond a requested distance, the
newly written cell is at that distance or just one ray farther.
Every possible history to this site contains a long sequence of
distinct increasing writes. The same history works under any
replacement that preserves the observed prefix.
-/
namespace Rule30.WriteChain

set_option Elab.async false
set_option maxHeartbeats 5000000

variable {w v : Wave} {j t pin bound : Nat} {e : Event} {events : List Event}

def Same (w v : Wave) (r : Nat) := ∀c t j,j≤r → w c t j=v c t j

theorem Path.transfer (h : Path w pin events e) (eq : Same w v e.ray) :
    Path v pin events e := by
  induction h with
  | root h =>
    apply Path.root
    rw [Diff,←eq _ _ _ (by exact Nat.le_refl _),←eq _ _ _ (by exact Nat.le_refl _)]
    exact h
  | @write history a j t past link ih =>
    have z := link.moves.1
    have same : Same w v a.ray := fun c t i l => eq c t i (by dsimp only;omega)
    have r : Same w v j := eq
    apply Path.write (ih same)
    refine ⟨link.moves,⟨link.kept.1,?_⟩,?_,?_⟩
    · intro q l b
      rw [Diff,←r _ _ _ (by omega),←r _ _ _ (by omega)]
      exact link.kept.2 _ l b
    · rw [←r _ _ _ (by omega),←r _ _ _ (by omega)]
      exact link.common
    intro c
    rw [←r _ _ _ (by omega),←r _ _ _ (by omega),←r _ _ _ (by omega)]
    exact link.uses c

private theorem earliest (l : bound≤j) (g : Diff w t j) :
    ∃s r,bound≤r ∧ Diff w s r ∧ ∀u k,u<s → bound≤k → w false u k=w true u k := by
  induction t using Nat.strongRecOn generalizing j with
  | ind t ih =>
    by_cases h : ∃u k,u<t ∧ bound≤k ∧ Diff w u k
    · obtain ⟨u,k,b,a,q⟩ := h
      exact ih u b a q
    exact ⟨t,j,l,g,fun u k b a => Classical.byContradiction fun q => h ⟨u,k,b,a,q⟩⟩

def Arrives (w : Wave) (pin bound : Nat) (events : List Event) (r t : Nat) :=
  bound≤r ∧ r≤bound+1 ∧
    Path w pin events ⟨r,t+1⟩ ∧
    ∀u k,u≤t → bound≤k → w false u k=w true u k

theorem crossing (h : Follows w)
    (initial : ∀j,Diff w 0 j → j=pin) (safe : ∀t j,Diff w t j → 2≤j)
    (b : pin<bound) (g : ∃t j,bound≤j ∧ Diff w t j) :
    ∃events r t,Arrives w pin bound events r t := by
  obtain ⟨_,_,l,q⟩ := g
  obtain ⟨s,r,lo,z,prev⟩ := earliest l q
  cases s with
  | zero => have := initial _ z;omega
  | succ t =>
    have hi : r≤bound+1 := by
      apply Nat.le_of_not_gt
      intro a
      have c := prev t
      let k := r-2
      have d : r=k+2 := by unfold k;omega
      apply z
      rw [d,h,h,localRule,localRule,c _ (by omega) (by omega),
        c _ (by omega) (by omega),c _ (by omega) (by omega)]
    obtain ⟨events,e,er,past,live⟩ := history h initial safe z
    have et : e.tick=t+1 := by
      have u := live.1
      by_cases y : e.tick=t+1
      · exact y
      exact False.elim ((live.2 _ (Nat.le_refl _) u)
        (prev _ _ (by omega) (by omega)))
    have eq : e=⟨r,t+1⟩ := by cases e;cases er;cases et;rfl
    exact ⟨events,r,t,lo,hi,eq ▸ past,fun u k a c => prev u k (by omega) c⟩

theorem Arrives.length (h : Arrives w pin bound events j t) :
    bound≤pin+2*events.length ∧ events.length≤t+1 := by
  have g := h.2.2.1.bounds
  exact ⟨Nat.le_trans h.1 g.2.1,g.2.2⟩

end Rule30.WriteChain
