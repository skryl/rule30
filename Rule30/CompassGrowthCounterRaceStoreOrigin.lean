import Rule30.CompassGrowthCounterRaceStoreLocate

/-!
Even the first-pass bit can be removed when the fixed program
parameter p is known. The right endpoint supplies a cutoff, so
the search never asks for a putative drain mark before the first
possible visit. A separately aligned comparison mark seeds the
first pass.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store

def limitBit (p : Nat) (w : Row) (b : Int) (r : Fin 13) (i j : Nat) :=
  if b=edge p+↑(meet p+rim none r i j) then valid w b none r i j
  else decide (∀ v : Fin 13, edge p+↑(visit p 0+1+rim (some v) r i j)≤b →
    valid w b (some v) r i j=true)

def entry (p : Nat) (w : Row) (b : Int) (r : Fin 13) (i j : Nat) :=
  bitAt w b (age i j) && limitBit p w b r i j

variable {p s m y i j : Nat} {prev : Option (Fin 13)} {z : Row}

theorem inView (a : Pass p s m y none z) (e : i+j≤y/13) (v : Fin 13)
    (u : edge p+↑(visit p 0+1+rim (some v) (phase y) i j)≤edge p+↑(date p m y i)) :
    valid (run z (date p m y i)) (edge p+↑(date p m y i)) (some v) (phase y) i j=true := by
  have f : s=meet p := a.entry.1
  let k := m+182*(y/13-i-j)+v.val-(13*y+39)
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

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store
