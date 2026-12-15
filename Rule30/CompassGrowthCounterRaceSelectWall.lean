import Rule30.CompassGrowthCounterRaceSelect

/-!
Until the competing lower signal reaches the detector, the
independent upper line supplies the expected periodic boundary,
unless its actual low pulse is already the winner.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Select
open Queue.Flare (bit)

variable {x y i t : Nat} {b : Bool}

def Continues (x y : Nat) (b : Bool) := x<y ∨ spin b y=true

theorem waiting (l : t≤clock y) {j : Int}
    (u : j<gate y-32*(↑(clock y)-↑t)) :
    run (rail y b) t j=run ether t j := by
  have h := (placed (commands y) b).wall (t:=t) (by rw [ticks];omega)
  rw [ticks,base] at h
  rw [rail,h _ u,periodic]
  apply Queue.Flare.same
  unfold Stop.left Queue.Flare.gate number
  omega

theorem protectedTop {z : Row} (g : Queue.Flare.Socket z (number y))
    (h : z (Queue.Flare.terminal (number y))=true) (d : Nat) {j : Int} (u : j≤17) :
    run z d j=run ether (clock y+d) j := by
  have f := (g.protected h d).1
  rw [f _ (by unfold Queue.Flare.gate number clock;omega),periodic]
  apply Queue.Flare.same
  unfold Queue.Flare.gate number
  omega

private theorem smallDraw (d : Nat) (l : d≤26) : Queue.Flare.draw d≤11 :=
  (by decide +kernel : ∀ k : Fin 27,Queue.Flare.draw k.val≤11) ⟨d,by omega⟩

theorem approaching {z : Row} (g : Queue.Flare.Socket z (number y))
    (h : z (Queue.Flare.terminal (number y))=false) (d : Nat)
    (l : clock y+d+100<due (scale y)) {j : Int} (u : j≤17) :
    run z d j=run ether (clock y+d) j := by
  by_cases p : d≤26
  · have f := (g.path h p).1
    have v := smallDraw d p
    rw [f _ (by unfold Queue.Flare.sendSite Queue.Flare.gate number clock;omega),periodic]
    apply Queue.Flare.same
    unfold Queue.Flare.sendPhase Queue.Flare.sendSite Queue.Flare.gate number
    omega
  have f := ((g.front h).run (d-26)).1
  rw [←run_add,show 26+(d-26)=d by omega] at f
  rw [f _ (by unfold Queue.Flare.center Queue.Flare.site number clock
              unfold clock due scale at l
              omega),periodic]
  apply Queue.Flare.same
  unfold Queue.Flare.center Queue.Flare.site Queue.Flare.phase number
  omega

theorem baseAt (h : Continues x y b) (l : t≤change (scale x)) {j : Int} (u : j≤17) :
    run (rail y b) t j=run ether t j := by
  by_cases c : t≤clock y
  · exact waiting c (by unfold gate Queue.Flare.gate number clock;omega)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge c)
  rw [run_add]
  cases e : spin b y
  · have a : x<y := h.resolve_right (by rw [e];decide)
    exact approaching (cut y b).1 ((cut y b).2.trans e) d (by unfold clock due scale;unfold change scale clock at l;omega) u
  exact protectedTop (cut y b).1 ((cut y b).2.trans e) d u

theorem agreeLow (l : t≤change (scale x))
    (w : ∀ k≤t,∀ i≤(17:Int),run (rail y b) k i=run ether k i)
    {j : Int} (u : j≤17) :
    run (board x y b) t j=run (Race.lower (scale x)) t j := by
  induction t generalizing j with
  | zero =>
    rw [run,run,board]
    split
    · rfl
    rename_i g
    have q := (under (scale x)).2 0 l j (by unfold right change;omega)
    have v := w _ (Nat.le_refl _) _ u
    rw [run,run] at q v
    rw [v,q]
  | succ t ih =>
    by_cases g : right (scale x)+↑(t+1:Nat)<j
    · rw [ahead _ _ _ _ g,w _ (Nat.le_refl _) _ u,(under _).2 _ l _ g]
    have p : j≤11 := by unfold right at g;omega
    rw [run,run,step,step,ih (by omega) (fun _ a => w _ (by omega)) (by omega),ih (by omega) (fun _ a => w _ (by omega)) (by omega),
      ih (by omega) (fun _ a => w _ (by omega)) (by omega)]

theorem below (h : Continues x y b) (l : t≤change (scale x)) {j : Int} (u : j≤17) :
    run (board x y b) t j=run (Race.lower (scale x)) t j :=
  agreeLow l (fun _ t _ q => baseAt h (Nat.le_trans t l) q) u

theorem initialLow (h : y≤x) (l : t≤clock y) {j : Int} (u : j≤17) :
    run (board x y b) t j=run (Race.lower (scale x)) t j := by
  apply agreeLow (by unfold clock at l;unfold change scale;omega) _ u
  intro k a i e
  exact waiting (Nat.le_trans a l) (by unfold gate Queue.Flare.gate number clock;omega)

theorem armed (h : Continues x y b) :
    Beacon.Armed (run (board x y b) (change (scale x))) 0 := by
  have a (j : Int) (l : j≤13) : run (board x y b) (change (scale x)) j=stopRow j := by
    rw [below h (Nat.le_refl _) (by omega),(under _).1]
  refine ⟨Stop.Wave.below high.live (fun j l => a _ (by change j<13 at l;omega)),?_⟩
  rw [a _ (by decide)]
  exact high.held

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Select
