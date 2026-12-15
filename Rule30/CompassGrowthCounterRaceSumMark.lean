import Rule30.CompassGrowthCounterRaceSumCell

/-!
The receiver need not be told the previous X remainder.
At positive stack depths all thirteen candidate marks lie
strictly between contacts. At the empty boundary one of them
aligns with the earlier genuine Y-zero write.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum
variable {p s m y i j : Nat} {prev : Option (Fin 13)} {z : Row}

theorem clear {v : Fin 13} (a : Pass p s m y (some v) z) (e : i+j<y/13) (u : Fin 13) :
    valid (run z (date p m y i)) (edge p+↑(date p m y i)) (some u) (phase y) i j=true := by
  obtain ⟨n,o,h,_⟩ := a.entry
  let k := n+182*(y/13-i-j)+14*v.val-14*u.val
  have f : visit p k+1+rim (some u) (phase y) i j=date p m y i := by
    dsimp [rim,phase,date,visit,refill,k]
    omega
  rw [valid,bitAt,read a.high f]
  simp only [Option.isSome_some,if_true]
  rw [a.stage.zero (by unfold finish visit at *;dsimp [k];omega) (by dsimp [k];omega),
    decide_eq_true (by dsimp [k];omega)]

def limitBit (p : Nat) (w : Row) (b : Int) (r : Fin 13) (i j : Nat) :=
  if b=edge p+↑(meet p+rim none r i j) then valid w b none r i j
  else decide (∀ v : Fin 13, edge p+↑(visit p 0+1+rim (some v) r i j)≤b →
    valid w b (some v) r i j=true)

def entry (p : Nat) (w : Row) (b : Int) (r : Fin 13) (i j : Nat) :=
  bitAt w b (age i j) && limitBit p w b r i j

theorem inView (a : Pass p s m y none z) (e : i+j≤y/13) (v : Fin 13)
    (u : edge p+↑(visit p 0+1+rim (some v) (phase y) i j)≤edge p+↑(date p m y i)) :
    valid (run z (date p m y i)) (edge p+↑(date p m y i)) (some v) (phase y) i j=true := by
  have f : s=meet p := a.entry.1
  let k := m+182*(y/13-i-j)+14*(y%13)-(13*y+39+14*v.val)
  have g : visit p k+1+rim (some v) (phase y) i j=date p m y i := by
    dsimp [rim,phase,date,visit,refill,k] at u ⊢
    omega
  have h : k<m+y := by
    have w : m=2 := a.entry.2.1
    dsimp [k];omega
  rw [valid,bitAt,read a.high g]
  simp only [Option.isSome_some,if_true]
  rw [a.stage.zero (by unfold visit;unfold meet at f;omega) (by omega),decide_eq_true (by omega)]

theorem sealed (a : Pass p s m y prev z) (e : i+j≤y/13) :
    limitBit p (run z (date p m y i)) (edge p+↑(date p m y i)) (phase y) i j=
      decide (i+j<y/13) := by
  cases prev with
  | none =>
    have f : m=2 := a.entry.2.1
    rw [limitBit]
    split
    · exact boundary a e
    rename_i u
    rw [decide_eq_true (show i+j<y/13 by dsimp [rim,date,visit,meet,refill] at u;omega)]
    exact decide_eq_true (inView a e)
  | some v =>
    obtain ⟨n,o,t,_⟩ := a.entry
    rw [limitBit,if_neg (by dsimp [rim,date,visit,meet,refill];omega)]
    by_cases b : i+j<y/13
    · rw [decide_eq_true b];exact decide_eq_true (fun w _ => clear a b w)
    rw [decide_eq_false b]
    apply decide_eq_false
    intro h
    have q := h v (by dsimp [rim,date,visit,refill,phase];omega)
    rw [boundary a e,decide_eq_false b] at q
    contradiction

theorem entered (a : Pass p s m y prev z) (e : i+j≤y/13) :
    entry p (run z (date p m y i)) (edge p+↑(date p m y i)) (phase y) i j=
      decide (j<y/13-i) := by
  rw [entry,writeRead a e,sealed a e,Bool.true_and,decide_eq_decide]
  omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum
