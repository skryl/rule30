import Rule30.DoubleRelayBobbinTrackLatchEdgeSparseCycle

/-! One loss suppresses the next eight possible losses. If a
matched interval loses its first endpoint, the last of the next
two intervals may still lose its second endpoint. In that case
the two intervals which follow are both intact. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Sparse
open Budget (heard Match)
set_option Elab.async false


variable {g : Nat → Bool} {lit : Bool} {f : Nat → Prop}
    {a b c n start spacing : Nat}
variable {u v : Nat → Nat} {i : Nat}

theorem Cycle.after_end (z : Cycle lit f u v) (p : Feed f g start spacing)
    (space : 8≤spacing) (l : start≤v i) (m : ¬heard g (v i)) :
    Intact g u v (i+1) ∧ Intact g u v (i+2) := by
  have keep := p.protect space m (z.ends i) (z.ends (i+1)) l
  change ∀t,v i<t → t≤v (i+2) → f t → heard g t at keep
  have := z.cross i
  have := z.inside (i+1)
  have : v (i+1)<u (i+2) := z.cross (i+1)
  have := z.inside (i+2)
  have x := (z.signal (i+1)).1
  have y := (z.signal (i+2)).1
  exact ⟨⟨keep _ (by omega) (by omega) x.1,keep _ (by omega) (by omega) x.2.2.1⟩,
         ⟨keep _ (by omega) (by omega) y.1,keep _ (by omega) (by omega) y.2.2.1⟩⟩

theorem Cycle.early (z : Cycle lit f u v) (p : Feed f g start spacing)
    (space : 8≤spacing) (l : start≤u i) :
    Intact g u v i ∨
    (Intact g u v (i+1) ∧ Intact g u v (i+2)) ∨
    (Intact g u v (i+3) ∧ Intact g u v (i+4)) := by
  have := z.inside i
  by_cases m : heard g (u i)
  · by_cases n : heard g (v i)
    · exact .inl ⟨m,n⟩
    exact .inr (.inl (z.after_end p space (by omega) n))
  have keep := p.protect space m (z.starts i) (z.starts (i+1)) l
  change ∀t,u i<t → t≤u (i+2) → f t → heard g t at keep
  have := z.cross i
  have := z.inside (i+1)
  have : v (i+1)<u (i+2) := z.cross (i+1)
  have := z.inside (i+2)
  have x := (z.signal (i+1)).1
  have y := (z.signal (i+2)).1
  by_cases r : heard g (v (i+2))
  · exact .inr (.inl ⟨⟨keep _ (by omega) (by omega) x.1,keep _ (by omega) (by omega) x.2.2.1⟩,
           ⟨keep _ (by omega) (by omega) y.1,r⟩⟩)
  exact .inr (.inr (z.after_end p space (by omega) r))

theorem Cycle.six (z : Cycle lit f u v) (p : Feed f g start spacing)
    (space : 8≤spacing) (l : start≤u 0) :
    ∃j,j<5 ∧ Intact g u v j ∧ Intact g u v (j+1) := by
  have := z.inside 0
  have : v 0<u 1 := z.cross 0
  rcases z.early p space l with h|h|h
  · rcases z.early p space (i:=1) (by omega) with k|k|k
    · exact ⟨0,by decide,h,k⟩
    · exact ⟨2,by decide,k⟩
    exact ⟨4,by decide,k⟩
  · exact ⟨1,by decide,h⟩
  exact ⟨3,by decide,h⟩

theorem Cycle.complete (z : Cycle lit f u v) (p : Feed f g start spacing)
    (space : 8≤spacing) (l : start≤u 0) (t : v 5<n) :
    alarm lit g n=true := by
  obtain ⟨j,k,x,y⟩ := z.six p space l
  exact z.detect p x y (Nat.lt_of_le_of_lt (z.ordered k) t)


end Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Sparse
