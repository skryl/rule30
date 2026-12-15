import Rule30.CompassGrowthCounterRaceDualUpper

/-!
Before the upper signal arrives, its entire observed region agrees
with the periodic reference wall. Doubling leaves just enough room
to test even the far upper shield one tick before each candidate alarm.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Dual
open Queue.Flare (bit Socket terminal)
open Select (spin)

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
    (h : z (Queue.Flare.terminal (number y))=true) (d : Nat) {j : Int} (u : j<72*↑(clock y)) :
    run z d j=run ether (clock y+d) j := by
  have f := (g.protected h d).1
  rw [f _ (by unfold Queue.Flare.gate number;omega),periodic]
  apply Queue.Flare.same
  unfold Queue.Flare.gate number
  omega

private theorem smallDraw (d : Nat) (l : d≤26) : Queue.Flare.draw d≤11 :=
  (by decide +kernel : ∀ k : Fin 27,Queue.Flare.draw k.val≤11) ⟨d,by omega⟩

theorem approaching {z : Row} (g : Queue.Flare.Socket z (number y))
    (h : z (Queue.Flare.terminal (number y))=false) (d : Nat)
    {j : Int} (u : j<72*↑(clock y)) (l : 2*j+↑d<208*↑(clock y)+26) :
    run z d j=run ether (clock y+d) j := by
  by_cases p : d≤26
  · have f := (g.path h p).1
    have v := smallDraw d p
    rw [f _ (by unfold Queue.Flare.sendSite Queue.Flare.gate number;omega),periodic]
    apply Queue.Flare.same
    unfold Queue.Flare.sendPhase Queue.Flare.sendSite Queue.Flare.gate number
    omega
  have f := ((g.front h).run (d-26)).1
  rw [←run_add,show 26+(d-26)=d by omega] at f
  rw [f _ (by unfold Queue.Flare.center Queue.Flare.site number
              omega),periodic]
  apply Queue.Flare.same
  unfold Queue.Flare.center Queue.Flare.site Queue.Flare.phase number
  omega

theorem far {j : Int} (u : j<72*↑(clock y))
    (h : 2*j+↑t<↑(due y) ∨ spin b y=true) :
    run (rail y b) t j=run ether t j := by
  by_cases c : t≤clock y
  · exact waiting c (by unfold gate Queue.Flare.gate number;omega)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge c)
  rw [run_add]
  cases e : spin b y
  · have a := h.resolve_right (by rw [e];decide)
    exact approaching (cut y b).1 ((cut y b).2.trans e) d u (by unfold due at a;omega)
  exact protectedTop (cut y b).1 ((cut y b).2.trans e) d u

theorem pure (g : i<y) {j : Int} (u : j≤gate i+4) (l : t<due i) :
    run (rail y b) t j=run ether t j := by
  have a := twice g
  have f := room i
  unfold gate Queue.Flare.gate number at u
  exact far (by omega) (.inl (by unfold due at *;omega))

theorem baseAt (h : Continues x y b) (l : t≤change x) {j : Int} (u : j≤17) :
    run (rail y b) t j=run ether t j := by
  have v := room y
  apply far (by omega)
  rcases h with a|f
  · have w := room x
    have d := twice a
    exact .inl (by unfold change at l;unfold due;omega)
  exact .inr f

theorem agreeLow (l : t≤change x)
    (w : ∀ k≤t,∀ i≤(17:Int),run (rail y b) k i=run ether k i)
    {j : Int} (u : j≤17) :
    run (board x y b) t j=run (lower x) t j := by
  induction t generalizing j with
  | zero =>
    rw [run,run,board]
    split
    · rfl
    rename_i g
    have q := under x (t:=0) (j:=j) (by unfold right change;omega)
    have v := w _ (Nat.le_refl _) _ u
    rw [run,run] at q v
    rw [v,q]
  | succ t ih =>
    by_cases g : right x+↑(t+1:Nat)<j
    · rw [ahead _ _ _ _ g,w _ (Nat.le_refl _) _ u,under _ g]
    have p : j≤13 := by unfold right at g;omega
    rw [run,run,step,step,ih (by omega) (fun _ a => w _ (by omega)) (by omega),ih (by omega) (fun _ a => w _ (by omega)) (by omega),
      ih (by omega) (fun _ a => w _ (by omega)) (by omega)]

theorem below (h : Continues x y b) (l : t≤change x) {j : Int} (u : j≤17) :
    run (board x y b) t j=run (lower x) t j :=
  agreeLow l (fun _ t _ q => baseAt h (Nat.le_trans t l) q) u

theorem installed (h : Continues x y b) :
    Socket (run (board x y b) (change x)) 0 ∧
    run (board x y b) (change x) 13=out (phase x) := by
  constructor
  · apply Stop.Wave.below high.live
    intro i hi
    change i<13 at hi
    rw [below h (Nat.le_refl _) (by omega),complete,target,Growth.replace,if_neg (by omega)]
  rw [below h (Nat.le_refl _) (by decide),arrived]

theorem armed (h : Continues x y b) (f : out (phase x)=true) :
    Beacon.Armed (run (board x y b) (change x)) 0 :=
  ⟨(installed h).1,(installed h).2.trans f⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Dual
