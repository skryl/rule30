import Rule30.FreshCarry

/-!
Every positive digit is first activated at a finite time. At such
an expansion the old terminal digit is read, its new value becomes
the carry and even the intervening dormant digits pass it on. The
first changed pair in a chosen register can be identified on the
physical orbit, independent of the later station clock.
-/
namespace Rule30.Rotor.Fresh
open Ruler Diagonal

structure Cross (n k : Nat) : Prop where
  prior : ∀ m, m≤n → (word m).length≤k+1
  crossed : k+1<(word (n+1)).length

variable {k n i m : Nat}

theorem cross (k : Nat) : ∃ n, Cross n k := by
  obtain ⟨d,e⟩ := grows (k+1)
  have go (t : Nat) (h : k+1<(word t).length) : ∃ n, Cross n k := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      cases t with
      | zero => simp [word,iterate] at h
      | succ t =>
        by_cases p : ∀ m, m≤t → (word m).length≤k+1
        · exact ⟨t,p,h⟩
        obtain ⟨m,q⟩ := Classical.not_forall.mp p
        have u : m≤t ∧ k+1<(word m).length := by
          apply Classical.byContradiction;intro z
          exact q (by omega)
        exact ih m (by omega) u.2
  exact go d (e d (by omega))

theorem Cross.prev (h : Cross n k) {m : Nat} (l : m≤n) :
    Tail (pairAt start m) (ref m) (k+1) :=
  fun i hi => (physical m).tail i (Nat.le_trans (h.prior m l) hi)

theorem Cross.active (h : Cross n k) : FreshAt start n k := by
  have old := h.prev (Nat.le_refl n)
  refine ⟨old,?_⟩
  intro z
  have tail : Tail (pairAt start (n+1)) (ref (n+1)) (k+1) := by
    intro i hi
    induction hi with
    | refl => exact z
    | @step r le ih =>
      have used : k+1≤r := le
      rw [relay,old _ (by omega),ih]
      exact (relay _ _ _).symm
  exact Nat.not_lt_of_ge ((physical _).least _ tail) h.crossed

/-- If the first reached digit k+1 is beyond the old end, no reset
intervenes between the updated data and that digit. Otherwise all
the later digits would already read background. -/
theorem Cross.pass (h : Cross n k) (lo : (word n).length≤i+1) (hi : i≤k) :
    pairAt start (n+1) i≠ref (n+1) i := by
  intro z
  have tail : Tail (pairAt start (n+1)) (ref (n+1)) i := by
    intro j hj
    induction hj with
    | refl => exact z
    | @step r le ih =>
      have used : i≤r := le
      rw [relay,(physical n).tail _ (by omega),ih]
      exact (relay _ _ _).symm
  exact (transmitted h.active).1 (tail _ hi)

theorem Cross.chain (h : Cross n k) (d : Nat) (large : d+3706≤k) :
    ∃ i, d≤i ∧ i≤k ∧ (word n).length=i+1 ∧
      pairAt start n i≠ref n i ∧ FreshAt start n i ∧
      (∀ j, i≤j → j≤k → pairAt start (n+1) j≠ref (n+1) j) := by
  have z : (word (n+1)).length≤(word n).length+3706 := wider _ _
  have l := h.prior n (Nat.le_refl n)
  have w := h.crossed
  let i := (word n).length-1
  have a : i+1=(word n).length := by unfold i;omega
  obtain ⟨q,f,_⟩ := edge_link (physical n) (physical (n+1)) a (by omega)
  exact ⟨i,by omega,by omega,a.symm,q,f,fun j e p => h.pass (by omega) p⟩

def arrival (n k : Nat) := n+1+(k+1)

theorem Cross.fresh (h : Cross n k) :
    First start (-2*↑(k+1:Nat)-1) (arrival n k) ∨
      First start (-2*↑(k+1:Nat)) (arrival n k) := by
  have e (t : Nat) (l : t<arrival n k) :
      (frame start t (-2*↑(k+1:Nat)-1),frame start t (-2*↑(k+1:Nat))) =
      (frame ground t (-2*↑(k+1:Nat)-1),frame ground t (-2*↑(k+1:Nat))) := by
    by_cases p : t<k+1
    · rw [before (by omega),before (by omega)]
    unfold arrival at l
    have v := h.prev (m:=t-(k+1)) (by omega) _ (Nat.le_refl (k+1))
    rw [ref,cells,cells,show t-(k+1)+(k+1)=t by omega] at v
    exact v
  have a := h.active.2
  rw [ref,cells,cells] at a
  by_cases z : frame start (arrival n k) (-2*↑(k+1:Nat)-1)=
      frame ground (arrival n k) (-2*↑(k+1:Nat)-1)
  · exact .inr ⟨fun t l => congrArg Prod.snd (e t l),fun v => a (Prod.ext z v)⟩
  exact .inl ⟨fun t l => congrArg Prod.fst (e t l),z⟩

end Rule30.Rotor.Fresh
