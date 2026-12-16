import Rule30.DoubleRelayBobbinTrackLatchEdgeSparseState

/-! Thin the high-only stream arbitrarily up to a cold start.
Thereafter separate two losses by at least `spacing` retained highs. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Sparse
open Budget (heard Match)
set_option Elab.async false


structure Feed (f : Nat → Prop) (g : Nat → Bool) (start spacing : Nat) : Prop where
  actual : ∀t,heard g t → start≤t ∧ f t
  apart : ∀i j,start≤i → i<j → f i → ¬heard g i → f j → ¬heard g j →
    count g i+spacing≤count g j

variable {g : Nat → Bool} {lit : Bool} {f : Nat → Prop}
    {a b c n start spacing : Nat}

theorem mono (g : Nat → Bool) (l : a≤b) : count g a≤count g b := by
  induction l with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [count];omega

theorem silent (g : Nat → Bool) (l : a≤b)
    (h : ∀t,a≤t → t<b → ¬heard g t) : count g b=count g a := by
  induction l with
  | refl => rfl
  | @step b l ih =>
    have z : g b=false := Bool.eq_false_iff.mpr (h b l (by omega))
    rw [count,z,Bool.toNat_false,Nat.add_zero]
    exact ih fun t v w => h t v (by omega)

theorem Feed.missing (p : Feed f g start spacing) (no : ¬Duo.pair lit f)
    (e : Match lit (heard g) a b) :
    ∃t,start≤t ∧ a<t ∧ t<b ∧ f t ∧ ¬heard g t ∧ count g b=count g t := by
  obtain ⟨⟨x,l,y,w⟩,r⟩ := e
  have m := p.actual a x
  have n := p.actual b y
  apply Classical.byContradiction
  intro z
  apply no
  refine ⟨a,b,⟨m.2,l,n.2,?_⟩,r⟩
  intro t u v q
  exact z ⟨t,by omega,u,v,q,w _ u v,silent g (by omega) (fun i s h => w i (by omega) h)⟩

theorem Feed.sound (p : Feed f g start spacing) (h : 5≤spacing)
    (r : alarm lit g n=true) : Duo.pair lit f := by
  apply Classical.byContradiction
  intro no
  obtain ⟨d,_,⟨b,l,⟨a,u⟩,m⟩,⟨c,v⟩⟩ := (exact _ _ _).mp r
  have bc : b≤c := by
    apply Nat.le_of_not_lt
    intro t
    exact v.1.2.2.2 _ t l u.1.2.2.1
  obtain ⟨i,s,_,w,x,y,z⟩ := p.missing no u
  obtain ⟨j,_,t,_,x',y',z'⟩ := p.missing no v
  have k := p.apart i j s (by omega) x y x' y'
  omega

theorem Feed.at_edge (p : Feed f g start spacing) (e : TrackChime.adjacent f a b) :
    count g b=count g a+(g a).toNat := by
  rw [← count]
  exact silent g e.2.1 fun i u v r => e.2.2.2 i u v (p.actual i r).2

theorem Feed.present (p : Feed f g start spacing) (r : Match lit f a b)
    (u : heard g a) (v : heard g b) : Match lit (heard g) a b :=
  ⟨⟨u,r.1.2.1,v,fun i s t h => r.1.2.2.2 i s t (p.actual i h).2⟩,r.2⟩


end Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Sparse
