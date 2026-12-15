import Rule30.CompassGrowthCounterTimerGeometry

/-!
The timer bit is below all inspected rays until one specified
handoff. It controls the duration of that handoff while leaving
the gate, successor and every source instruction unchanged.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Fast.Timer
open Delay (power ray Regular Shadow Even)

variable {k : Nat} (p : Program k) (c : State k) (n t : Nat)

theorem difference (b : Bool) :
    let u := base p c n t
    let v := row p c n t b
    v=u ∨ ∃ j≤site p c n t, Shadow u v j := by
  let u := base p c n t
  let v := row p c n t b
  obtain ⟨a,e,_,g,_⟩ := shape p c n t b
  by_cases d : v.data=u.data
  · left
    have l : v.bound=u.bound := (measured_at p (2^(4*slack n t)) c).1
    exact show v=u from by rw [←show Window.mk v.data v.bound=v from rfl,d,l]
  right
  obtain ⟨j,f⟩ := exists_rightmost d g
  have l : j≤site p c n t := by
    by_cases h : j≤site p c n t
    · exact h
    exact False.elim (f.1 (g _ (by omega)))
  have h : v.width=v.bound := e
  exact ⟨j,l,⟨by change Scale.Fresh.Ready v.data _;rw [h];exact a,e,f⟩⟩

theorem through (e : Even k) (b : Bool) :
    let u := base p c n t
    let v := row p c n t b
    Holds p c v ∧ ∀ i≤n, elapsed p v i=elapsed p u i := by
  have h := regular p c n t
  rcases difference p c n t b with y|⟨j,l,a⟩
  · rw [y]
    exact ⟨h.holds,fun _ _ => rfl⟩
  have f := Int.lt_of_le_of_lt l (before p c n t e)
  have d := h.deeper (Nat.zero_le n)
  rw [show state p (base p c n t) 0=base p c n t from rfl] at d
  exact ⟨a.same h (Int.lt_of_lt_of_le f d),fun i hi => (a.until h f i hi).1⟩

theorem ordinary (e : Even k) :
    let u := base p c n t
    let b := referenceBit p c n t
    elapsed p (row p c n t b) (n+1)=elapsed p u (n+1) := by
  let b := referenceBit p c n t
  have h := regular p c n t
  dsimp only
  rcases difference p c n t b with y|⟨j,l,a⟩
  · exact congrArg (fun v => elapsed p v (n+1)) y
  have f : j<site p c n t := by
    by_cases r : j=site p c n t
    · have g := a.diff.1
      rw [r] at g
      exact False.elim (g (shape p c n t b).2.2.1)
    omega
  rw [address p c n t e] at f
  exact (a.until h f _ (Nat.le_refl _)).1

theorem delayed (e : Even k) :
    let b := referenceBit p c n t
    elapsed p (row p c n t b) (n+1)<elapsed p (row p c n t (!b)) (n+1) := by
  let u := base p c n t
  let b := referenceBit p c n t
  let v := row p c n t (!b)
  let j := site p c n t
  have h := regular p c n t
  obtain ⟨f,l,y,d,_⟩ := shape p c n t (!b)
  have a : Shadow u v j := by
    have r : v.width=v.bound := l
    refine ⟨by rw [r];exact f,l,?_,d⟩
    change (row p c n t (!b)).data (site p c n t)≠b
    rw [y]
    simp
  have g := before p c n t e
  have q := (through p c n t e (!b)).1
  obtain ⟨z,o⟩ := a.until h g n (Nat.le_refl _)
  have r := h.always n
  have i : ray k (follow p (state p u n))≤j := by
    have m := address p c n t e
    rw [state,Stop.successor] at m
    rw [show ray k (follow p (state p u n))=j from m.symm]
    exact Int.le_refl _
  have s := (o.long r g i).2.2
  have k0 : jump p (post (state p u n))<256*(post (state p u n)).width := r.short
  change Regular p c u at h
  change Holds p c v at q
  have m : elapsed p u (n+1)<elapsed p v (n+1) := by
    rw [←(schedule h.holds n).2,←(schedule q n).2,z,cost,cost]
    omega
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (ordinary p c n t e)) m

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Fast.Timer
