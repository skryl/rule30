import Rule30.DoubleTapeReceiverLoop

/-! A receiver may drive arbitrarily many further receivers. Spacing
143 sites relays the first guarded high by exactly 26 samples. The
higher station may have waited for any number of failed operations. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver
open Queue.Flare
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

variable {x : Row} {d k m : Nat}

private theorem stockBelow (s : Open x (d+11*m)) (pos : 0<m) (i : Int)
    (lo : i≤port d+1) : x i=Queue.Flare.bit (26+(i-port d)) := by
  rw [s.1 i (by unfold port start at *;omega)]
  exact Queue.Flare.same (by unfold port start;omega)

theorem Open.lower (s : Open x (d+11*m)) : Open x d := by
  by_cases e : m=0
  · subst m
    simpa using s
  apply opened
  · exact fun i hi => stockBelow s (by omega) i (by omega)
  rw [stockBelow s (by omega) _ (by omega),show 26+(port d+1-port d)=27 by omega]
  decide

private theorem lowerOff (s : Open x (d+11*m)) (pos : 0<m) : x (port d)=false := by
  rw [stockBelow s pos _ (by omega),Int.sub_self]
  decide

theorem Open.waits (s : Open x (d+11*m)) (h : Before x (d+11*m) k) : Before x d k := by
  by_cases e : m=0
  · subst m
    simpa using h
  intro r hr
  exact lowerOff (s.hold (k:=r) (fun i hi => h i (by omega))) (by omega)

private theorem flight (s : Open x (d+11*m)) (h : Onset x (d+11*m) k)
    (g : Guard (run x (11*k)) (d+11*m)) (r : Nat) (pos : k<r) :
    Wave (run x (11*r)) (site (d+11*m+1)) (18+11*(r-k)) := by
  have f := ((s.hold h.1).launch h.2 g).run (11*(r-k)-8)
  rwa [←run_add,←run_add,show 11*k+(8+(11*(r-k)-8))=11*r by omega,
    show 26+(11*(r-k)-8)=18+11*(r-k) by omega] at f

private theorem propagated (s : Open x (d+11*m)) (h : Onset x (d+11*m) k)
    (g : Guard (run x (11*k)) (d+11*m)) (pos : 0<m) :
    let z := run x (11*(k+26*m))
    z (port d)=true ∧ Guard z d := by
  have f := flight s h g (k+26*m) (by omega)
  rw [Wave,show center (site (d+11*m+1)) (18+11*(k+26*m-k))=port d-1 by
    unfold center site port start;omega,show (18+11*(k+26*m-k))%26=18 by omega] at f
  have a (v : Fin 32) : (Queue.Flare.flight 18).testBit v.val=true →
      v.val.testBit 1=true ∧ (v.val.testBit 2=true ∨ v.val.testBit 3=true) := by
    decide +revert +kernel
  let z := run x (11*(k+26*m))
  have v := a ⟨word z (port d-1) 5,short ..⟩ f.2
  dsimp only at v
  rw [word_bit _ _ (by decide),word_bit _ _ (by decide),word_bit _ _ (by decide),
    show port d-1+↑(1:Nat)=port d by omega,
    show port d-1+↑(2:Nat)=port d+1 by omega,
    show port d-1+↑(3:Nat)=port d+2 by omega] at v
  exact ⟨v.1,v.2.imp_right Or.inl⟩

theorem Open.forward (s : Open x (d+11*m)) (h : Onset x (d+11*m) k)
    (g : Guard (run x (11*k)) (d+11*m)) :
    Onset x d (k+26*m) ∧ Guard (run x (11*(k+26*m))) d := by
  by_cases e : m=0
  · subst m
    simpa using And.intro h g
  obtain ⟨on,guard⟩ := propagated s h g (by omega)
  refine ⟨⟨?_,on⟩,guard⟩
  intro r hr
  by_cases le : r≤k
  · exact lowerOff (s.hold (k:=r) (fun i hi => h.1 i (by omega))) (by omega)
  have f := flight s h g r (by omega)
  rw [raw,f.1 _ (by unfold center site port start;omega),Queue.Flare.same (j:=26)
    (by unfold Queue.Flare.phase center site port start;omega)]
  decide

theorem Open.relay (s : Open x (d+11*m)) (h : Qualified x (d+11*m)) :
    Qualified x d ∧ ((∃ r, raw x d r=true) ↔ ∃ k, raw x (d+11*m) k=true) := by
  have lift (r : Nat) (a : Onset x d r) :
      ∃ k, Onset x (d+11*m) k ∧ r=k+26*m := by
    have b : ∃ k, raw x (d+11*m) k=true := by
      apply Classical.byContradiction
      intro never
      have off (u : Nat) : raw x (d+11*m) u=false :=
        Bool.eq_false_iff.mpr (fun v => never ⟨u,v⟩)
      have z := s.waits (k:=r+1) (fun i _ => off i)
      exact Bool.false_ne_true ((z r (by omega)).symm.trans a.2)
    obtain ⟨u,w⟩ := earliest b
    have z := (s.forward w (h u w)).1
    refine ⟨u,w,?_⟩
    rcases Nat.lt_trichotomy r (u+26*m) with lt|eq|gt
    · exact (Bool.false_ne_true ((z.1 r lt).symm.trans a.2)).elim
    · exact eq
    exact (Bool.false_ne_true ((a.1 _ gt).symm.trans z.2)).elim
  have qual : Qualified x d := by
    intro r a
    obtain ⟨k,e,rfl⟩ := lift r a
    exact (s.forward e (h k e)).2
  exact ⟨qual,(s.lower.eventually qual).symm.trans (s.eventually h)⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver
