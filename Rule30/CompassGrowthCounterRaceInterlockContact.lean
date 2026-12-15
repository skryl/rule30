import Rule30.CompassGrowthCounterRaceInterlock

/-!
The guard applies uniformly at all positive drain visits on
any pass. The next scheduled probe can be just one visit away.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Interlock
open Queue.Flare (lit)
open Stop (detector)

def Input (w z : Row) := ∀ j≥ -19,w j=trigger z j

variable {w z : Row} {p s m y k : Nat} {r : Option (Fin 13)}

theorem Input.track (f : Input w z) (t : Nat) {j : Int} (l : -19+↑t≤j) :
    run w t j=run (trigger z) t j := by
  apply light_cone
  exact fun k g _ => f _ (by omega)

theorem Input.pins (f : Input w z) (a : Clear z) :
    run w 14 4=true ∧ run w 14 5=true := by
  rw [f.track 14 (by decide),f.track 14 (by decide),
    a.trace 14 (by decide) _ (by decide) (by decide),
    a.trace 14 (by decide) _ (by decide) (by decide)]
  exact Interlock.pins

theorem Input.first (f : Input w z) (a : Clear z) : Queue.Flare.first w 17 := by
  have b {t : Nat} (e : t≤17) (j : Int) (l : -2≤j) (u : j≤1) :
      run w t j=run marked t j := by
    rw [f.track t (by omega)]
    by_cases v : t≤14
    · exact a.trace t v j (by omega) (by omega)
    rw [show t=14+(t-14) by omega,run_add,run_add]
    apply light_cone
    exact fun k g h => a.trace 14 (by decide) _ (by omega) (by omega)
  have h {t : Nat} (e : t≤17) : lit (run w t) ↔ t=17 := by
    rw [←flash e,lit,lit,b e _ (by decide) (by decide),b e _ (by decide) (by decide),
      b e _ (by decide) (by decide),b e _ (by decide) (by decide)]
  exact ⟨(h (by decide)).mpr rfl,fun t l q => Nat.ne_of_lt l ((h (by omega)).mp q)⟩

theorem Input.old (f : Input w z) (t : Nat) {j : Int} (l : -9+↑t<j) :
    run w t j=run z t j :=
  (f.track t (by omega)).trans ((front z t).2 _ l)

def time (p n : Nat) := visit p n-14

theorem sync (p n : Nat) : time p n+14=visit p n := by unfold time visit;omega

theorem clear (a : Pass p s m y r z) (e : k<y) :
    Clear (run z (time p (m+k))) := by
  have h := a.stage.roomFor (i:=m+k) (by omega)
  have u := a.stage.roomFor a.stage.bound
  have b := a.stage.ready
  have g := b.mount (by omega)
  intro t l j c d
  let v := time p (m+k)+t-s
  have q : s+v=time p (m+k)+t := by unfold v time;omega
  have f : s+v≤visit p (m+y) := by unfold time visit at *;omega
  have x := b.ideal.low f j (by omega)
  rw [←run_add,←q,run_add,g.above (by unfold gap finish;omega),x,
    behind _ _ (by unfold ray;unfold time visit at *;omega),←run_add,periodic,periodic]
  apply Queue.Flare.same
  unfold time visit base at q
  omega

theorem ordinary (a : Pass p s m y r z) (e : k<y) :
    let w := run z (visit p (m+k))
    w 4=false ∧ w 5=false ∧ w 6=false ∧ w 7=true := by
  have h := a.stage.roomFor (i:=m+k) (by omega)
  have f := a.stage.ready.pins (i:=m+k) (by omega) (by omega)
  rw [look,←run_add,Nat.add_sub_of_le (by omega),decide_eq_false (by omega)] at f
  exact f

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Interlock
