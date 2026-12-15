import Rule30.CompassGrowthCounterRaceStrideEast

/-!
At each eastern endpoint the reader is back at physical
site zero. Its sole unbounded coordinate is four times
the unit distance to the next western zero.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride

variable {x y q : Nat}

def endpoint (x q : Nat) : Check :=
  ⟨March.testX x+2+1144*q,2+1144*q,1144*(q:Int),false⟩

theorem meeting (x : Nat) (a : 0<q) : east x q q 0=endpoint x q := by
  dsimp [east,endpoint]
  rw [decide_eq_false (Nat.ne_of_gt a),show shift false=0 by rfl]
  simp only [Check.mk.injEq,and_true]
  omega

theorem start (h : x<y) :
    Visit x y (March.westAt true (y-x) 0) (west x true (y-x) 0 0) := by
  rw [←entered]
  exact crossing h

theorem amount (h : x<y) (j : Nat) : 0<March.size (y-x) j := by
  rw [March.amount]
  exact Nat.mul_pos (by omega) (Nat.pow_pos (by decide))

theorem growing (h : x<y) (j : Nat) :
    let m := March.size (y-x) j
    Visit x y (March.eastAt m 0) (east x m 0 0) := by
  induction j with
  | zero => exact eastStart h (by omega : 0<y-x) (start h)
  | succ j ih =>
    have p := westStart h (amount h j) (eastVisit h ih (Nat.le_refl _))
    exact eastStart h (amount h j) p

theorem returned (h : x<y) (j : Nat) :
    let m := March.size (y-x) j
    Visit x y ⟨.east,2*m,0⟩ (endpoint x m) ∧
    Beacon.Marker (run (March.physical x y) (endpoint x m).t) 0 := by
  dsimp only
  rw [←meeting x (amount h j)]
  have p := eastVisit h (growing h j) (Nat.le_refl _)
  have g (q : Nat) : March.eastAt q q=⟨.east,2*q,0⟩ := by simp [March.eastAt]
  rw [g] at p
  exact ⟨p,anchor h (amount h _) _⟩

theorem late (h : x<y) (j : Nat) :
    j<March.size (y-x) j ∧ j<(endpoint x (March.size (y-x) j)).t := by
  have g : j<March.size (y-x) j := by
    induction j with
    | zero => exact amount h _
    | succ j ih => rw [March.size];omega
  exact ⟨g,by dsimp [endpoint];omega⟩

theorem clock (h : x<y) (j : Nat) :
    let t := (endpoint x (March.size (y-x) j)).t
    let z := Race.code.row (March.input x y)
    Silence (run z) (listen x) ∧ Break (edit z t) (listen x) t := by
  dsimp only
  rw [March.encoded]
  refine ⟨quiet h,signal (returned h j).2 (quiet h) ?_⟩
  have g := amount h j
  dsimp [listen,change,endpoint,March.testX]
  omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride
