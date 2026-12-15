import Rule30.CompassTridentRun

/-!
Reverse simulation on all sensor inputs, even off the installed Queue
language. A completed three-marker run is exactly a completed reference
run, at identical positions and with the same numbers of west and east
moves. No assumption of eventual contact is imposed on the input row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Trident

variable {x y : Row} {e l : Bool} {v w : Bank} {m n : Nat} {s u : Trestle.Bank}

private theorem liftSeek (f : Seek x v m y w l) (z : Trestle.Bank) :
    ∃ t, Trestle.Seek x z m y t l := by
  induction f generalizing z with
  | right a => exact ⟨_,.right a⟩
  | left a b => exact ⟨_,.left a b⟩
  | step a b _ ih =>
    obtain ⟨t,u⟩ := ih (Trestle.west z)
    exact ⟨t,.step a b u⟩

private theorem total (e l : Bool) (x : Row) (f : Stable s) (ok : Bool) :
    ∃ n y t b, Trestle.Flight e l x s ok n y t b := by
  induction k : s.inwards.toNat generalizing s x ok with
  | zero =>
    have := f.1
    exact ⟨_,_,_,_,.hit (by omega)⟩
  | succ r ih =>
    have a : s.inwards≠0 := by omega
    obtain ⟨_,_,_,_,p⟩ := ih (Ruler.frame x 1) (f.east a e) (Trestle.observe s l x ok)
      (by simp only [Trestle.east];omega)
    exact ⟨_,_,_,_,.move a p⟩

theorem liftFlight (h : Fresh s) (b t : Bool)
    (a : Flight e l x (startAt s b) m y w t) :
    ∃ u, Trestle.Flight e l x s false m y u t ∧ Fresh u ∧ pack u=w := by
  obtain ⟨_,_,_,_,p⟩ := total e l x h.stable false
  obtain ⟨j,q⟩ := transferFlight h.stable (Int.le_of_lt h.2.2.1) p b
  obtain ⟨rfl,rfl,rfl,rfl⟩ := q.unique a
  exact ⟨_,p,j,rfl⟩

private theorem liftSeriesAux (a : Series l e x v n y w)
    (h : Fresh s) (b : Bool) (g : startAt s b=v) :
    ∃ u, Trestle.Series l e x s n y u ∧ Fresh u ∧ pack u=w := by
  induction a generalizing s b with
  | stop f =>
    rw [←g] at f
    obtain ⟨_,p,j,q⟩ := liftFlight h b true f
    exact ⟨_,.stop p,j,q⟩
  | next f _ ih =>
    rw [←g] at f
    obtain ⟨_,p,j,q⟩ := liftFlight h b false f
    obtain ⟨_,k,r,t⟩ := ih j false q
    exact ⟨_,.next p k,r,t⟩

theorem same (h : Fresh s) :
    Run x (pack s) m n y w ↔ ∃ u, Trestle.Run x s m n y u ∧ Fresh u ∧ pack u=w := by
  constructor
  · rintro ⟨z,c,b,a,f⟩
    obtain ⟨t,q⟩ := liftSeek a s
    obtain ⟨j,l,g⟩ := transferSeek h q false
    obtain ⟨_,_,k,_⟩ := g.unique a
    obtain ⟨_,r,v,p⟩ := liftSeriesAux f j l k
    exact ⟨_,⟨_,_,_,q,r⟩,v,p⟩
  rintro ⟨u,a,_,rfl⟩
  exact (transfer h a).2

theorem same_endpoints (h : Fresh s) (g : Fresh u) :
    Run x (pack s) m n y (pack u) ↔ Trestle.Run x s m n y u := by
  constructor
  · intro f
    obtain ⟨_,a,b,c⟩ := (same h).mp f
    rwa [pack_injective b g c] at a
  exact fun f => (transfer h f).2

end Rule30.Rotor.Front.Pair.Compass.Trident
