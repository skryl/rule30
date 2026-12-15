import Rule30.CompassGrowthCounterRaceSelectFresh

/-!
At every actual selector read, forcing just the current selector
preserves the rest of the halting decision. A polarity reversal
survives any number of following toggles. When X runs out first,
both polarities remain silent.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Select
open Queue.Flare (lit)
open Stop (detector)

variable {x y i : Nat} {b v : Bool}

theorem presented (g : i≤y) (h : spin v (y-i)=false) (b : Bool) :
    let z := edit y i v (rail y b)
    let k := due (scale y)-clock i
    detector.fires (run z k) ∧ ∀ t<k,¬detector.fires (run z t) := by
  obtain ⟨f,l⟩ := openRail (v:=v) (b:=b) g
  have p : 8*(segments (y-i)).length≤number y := by rw [size];unfold number clock;omega
  have r := f.first p (by rw [l,remaining,h])
  rw [show Line.arrival (number y) (segments (y-i))=due (scale y)-clock i by
    unfold Line.arrival number Stop.alarm
    rw [size]
    unfold clock scale due
    omega] at r
  exact r

theorem report (l : y≤x) (g : i≤y) (h : spin v (y-i)=false) (b : Bool) :
    let z := edit y i v (board x y b)
    let k := due (scale y)-clock i
    detector.fires (run z k) ∧ ∀ t<k,¬detector.fires (run z t) := by
  have u : clock i+(due (scale y)-clock i)+14≤change (scale x) := by
    unfold clock due change scale;omega
  obtain ⟨a,c⟩ := presented g h b
  exact ⟨(earlier u).mpr a,fun t r f => c t r
    ((earlier (by omega : clock i+t+14≤change (scale x))).mp f)⟩

theorem screened (a : i≤x) (g : i≤y) (h : x<y ∨ spin v (y-i)=true) (b : Bool) :
    ¬detector.eventually (edit y i v (board x y b)) := by
  let d := change (scale x)-clock i
  have c : clock i+d=change (scale x) := by unfold d change scale clock;omega
  have f (j : Int) (l : j≤13) :
      run (edit y i v (board x y b)) d j=stopRow j := by
    rw [laterLow g h (by omega) (by omega),c,(under _).1]
  have u : Beacon.Armed (run (edit y i v (board x y b)) d) 0 :=
    ⟨Stop.Wave.below high.live (fun j l => f _ (by change j<13 at l;omega)),
      (f _ (by decide)).trans high.held⟩
  rintro ⟨t,r⟩
  by_cases l : d≤t
  · exact u.quiet ⟨t-d,by rwa [←run_add,Nat.add_sub_of_le l]⟩
  by_cases e : clock i+t+14≤change (scale x)
  · have z := (earlier e).mp r
    cases k : spin v (y-i)
    · have q := h.resolve_right (by rw [k];decide)
      exact (presented g k b).2 t (by
        unfold clock change scale at e
        unfold due scale clock
        omega) z
    obtain ⟨p,m⟩ := openRail (v:=v) (b:=b) g
    have bound : 8*(segments (y-i)).length≤number y := by rw [size];unfold number clock;omega
    exact p.quiet bound (by rw [m,remaining,k]) ⟨t,z⟩
  rw [Stop.fires,lit,laterLow g h (by omega) (by decide),laterLow g h (by omega) (by decide),
    laterLow g h (by omega) (by decide),laterLow g h (by omega) (by decide)] at r
  exact dark (scale x) (t:=clock i+t) (d:=d-t) (by omega) (by omega) r

theorem impact (a : i≤x) (g : i≤y) (b v : Bool) :
    detector.eventually (edit y i v (board x y b)) ↔ y≤x ∧ spin v (y-i)=false := by
  constructor
  · intro r
    refine ⟨Nat.le_of_not_gt (fun h => screened (v:=v) a g (.inl h) b r),?_⟩
    cases k : spin v (y-i)
    · rfl
    exact False.elim (screened a g (.inr k) b r)
  exact fun h => ⟨_,(report h.1 g h.2 b).1⟩

theorem flipped (l : y≤x) (g : i≤y) (b : Bool) :
    let z := run (board x y b) (clock i)
    detector.eventually (reversed z (wire y i)) ↔ ¬detector.eventually (board x y b) := by
  have a := Nat.le_trans g l
  have e : run (board x y b) (clock i) (wire y i)=spin b i := carry a g b
  have f (m : Nat) : spin (spin b i) m=spin b (i+m) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [spin,ih,Nat.add_succ,spin]
  dsimp only
  rw [reversed,e,show Growth.replace (run (board x y b) (clock i)) (wire y i) (!(spin b i))=
    edit y i (!(spin b i)) (board x y b) by rfl,impact a g,opposite,f,
    Nat.add_sub_of_le g,verdict]
  cases spin b y <;> simp [l]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Select
