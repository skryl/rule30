import Rule30.DoubleRelayBobbinTrackLatchStrobeCache

/-! Two consecutive replacements without a report would force two
highs nineteen commands apart. In the repeating part every positive
offset is even, so this cannot occur. The receiver therefore reports
in every sufficiently late group of 39 retained intervals. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Strobe.Cache
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

variable {P v : Word} {H : Prop} {r : Nat → Nat}

theorem stable (h : Emitter P v H) (g : H) :
    ∃t,∀n,t≤n →
      Interval.terminal (line (table P) (Weave.input v) n) ∧
      (High (initial P v) n → (n-t)%2=0) := by
  obtain ⟨j,d⟩ := h.stable g
  have z : iterateSource CTS.next (initial P v) j=seed P := (d 0).1
  refine ⟨j,?_⟩
  intro n l
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  constructor
  · change Interval.terminal (iterateSource CTS.next (initial P v) (j+k)).tape
    rw [Code.plus,z]
    exact ⟨Nat.lt_succ_of_le (Width.locked P k).2,(Width.locked P k).1⟩
  intro y
  have e : High (seed P) k := by
    rw [High,Code.plus,z] at y
    exact y
  rw [high_iff] at e
  omega

theorem windows (h : Emitter P v H) (b : ∀i,r i<r (i+1)) (a e : Nat) (x : H) :
    ∃n,∀i,n≤i → ∃k,i≤k ∧ k<i+39 ∧
      hits (received (table P) (Weave.input v) r a e) k=true := by
  have live : ∀i,line (table P) (Weave.input v) i≠[] := h.ongoing
  obtain ⟨n,y⟩ := stable h x
  refine ⟨n+19,fun i m => ?_⟩
  let f := received (table P) (Weave.input v) r a e
  obtain ⟨j,d,s,u⟩ := bound live b a e i
  have l := distance b (by omega : 0≤i)
  have a0 := (y (r j) (by omega)).1
  obtain ⟨k,g,w,f0,z⟩ := update live b a e d u
  have g1 := distance b (by omega : j≤k+1)
  have b1 := y (r (k+1)) (by omega)
  rcases progress h b a e (by omega : j≤k) a0 b1.1 f0 z with hit|⟨date,high⟩
  · exact ⟨k,g,by omega,hit⟩
  have t : held f (k+1)=f (k+1) := by
    unfold f
    rw [held,f0,if_pos z]
  obtain ⟨k',g',w',f1,z'⟩ := update live b a e (Nat.le_refl _) t
  have g2 := distance b (by omega : k+1≤k'+1)
  have b2 := y (r (k'+1)) (by omega)
  rcases progress h b a e g' b1.1 b2.1 f1 z' with hit'|⟨date',high'⟩
  · exact ⟨k',by omega,by omega,hit'⟩
  have := b1.2 high
  have := b2.2 high'
  omega

theorem detects (h : Emitter P v H) (b : ∀i,r i<r (i+1)) (a e n : Nat) :
    (∃k,n≤k ∧ hits (received (table P) (Weave.input v) r a e) k=true) ↔ H := by
  constructor
  · rintro ⟨k,_,z⟩
    exact sound h b a e k z
  intro g
  obtain ⟨i,u⟩ := windows h b a e g
  obtain ⟨k,l,_,z⟩ := u (i+n) (by omega)
  exact ⟨k,by omega,z⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Strobe.Cache
