import Rule30.CompassTridentFlight

/-!
Each successful flight starts the next search at the same physical
positions. Each failure starts an extension immediately. The two
natural indices of Run label directions taken and never enter a guard.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Trident

inductive Series (l : Bool) : Bool → Row → Bank → Nat → Row → Bank → Prop
  | stop {e x z n y v} : Flight e l x z n y v true → Series l e x z n y v
  | next {e x z n y v k u w} : Flight e l x z n y v false →
      Series l true y v k u w → Series l e x z (n+k) u w

def Run (x : Row) (v : Bank) (m n : Nat) (y : Row) (w : Bank) : Prop :=
  ∃ z u l, Seek x v m z u l ∧ Series l false z u n y w

variable {x y y' : Row} {e l : Bool} {z v v' : Bank} {m n m' n' : Nat}
  {s u : Trestle.Bank}

theorem Series.unique (a : Series l e x z m y v)
    (b : Series l e x z n y' v') : m=n ∧ y=y' ∧ v=v' := by
  induction a generalizing n y' v' with
  | stop a =>
    cases b with
    | stop g => obtain ⟨rfl,rfl,rfl,_⟩ := a.unique g;exact ⟨rfl,rfl,rfl⟩
    | next g _ => obtain ⟨_,_,_,u⟩ := a.unique g;contradiction
  | next a _ ih =>
    cases b with
    | stop g => obtain ⟨_,_,_,u⟩ := a.unique g;contradiction
    | next g b =>
      obtain ⟨rfl,rfl,rfl,_⟩ := a.unique g
      obtain ⟨rfl,rfl,rfl⟩ := ih b
      exact ⟨rfl,rfl,rfl⟩

theorem Run.unique (p : Run x z m n y v) (q : Run x z m' n' y' v') :
    m=m' ∧ n=n' ∧ y=y' ∧ v=v' := by
  obtain ⟨_,_,_,r,s⟩ := p
  obtain ⟨_,_,_,t,u⟩ := q
  obtain ⟨rfl,rfl,rfl,rfl⟩ := r.unique t
  obtain ⟨rfl,rfl,rfl⟩ := s.unique u
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem transferSeries (h : Fresh s) (a : Trestle.Series l e x s m y u) (b : Bool) :
    Fresh u ∧ Series l e x (startAt s b) m y (pack u) := by
  induction a generalizing b with
  | stop f =>
    obtain ⟨j,k⟩ := transferFlight h.stable (Int.le_of_lt h.2.2.1) f b
    exact ⟨j,.stop k⟩
  | next f _ ih =>
    obtain ⟨j,k⟩ := transferFlight h.stable (Int.le_of_lt h.2.2.1) f b
    obtain ⟨p,q⟩ := ih j false
    exact ⟨p,.next k q⟩

theorem transfer (h : Fresh s) (a : Trestle.Run x s m n y u) :
    Fresh u ∧ Run x (pack s) m n y (pack u) := by
  obtain ⟨_,_,_,r,t⟩ := a
  obtain ⟨j,b,k⟩ := transferSeek h r false
  obtain ⟨p,q⟩ := transferSeries j t b
  exact ⟨p,_,_,_,k,q⟩

theorem record {d i j k : Nat} {a b : ForwardBounce.Desk}
    (p : ForwardLocal.probe d a b i) (t : b.time=a.time+2^k)
    (r : b.lag<Trestle.period d k) (g : a.lag<Trestle.period d j) (c : j≤k) :
    Run a.scene (pack (Trestle.home d j a.lag)) (b.lag-a.lag) (Trestle.period d k)
      b.scene (pack (Trestle.home d k b.lag)) ∧
      (pack (Trestle.home d k b.lag)).shade.val=i := by
  obtain ⟨u,v⟩ := Trestle.record p t r g c
  exact ⟨(transfer (by simp [Fresh,Trestle.home,g]) u).2,v⟩

end Rule30.Rotor.Front.Pair.Compass.Trident
