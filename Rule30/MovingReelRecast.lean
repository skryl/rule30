import Rule30.MovingReelBallotOrbit

/-!
A single change to site 9 at a winning low contact cancels the
report, restores the programmed western field and vetoes all
later low tests. This is a diagnostic on a separate trajectory.
-/
namespace Rule30.MovingReel.Ballot
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Rotor.Front.Pair.Compass.Queue.Flare (lit first)
open Cancel.Feedback.Cascade (Low load pull splice)
open Gauge (base check pulse window Shield)
open Spark (altered)

variable {x y z w : Row} {k : Nat} {j : Int}

theorem join (r : Int) (t : r+↑k<5) (f : Low x y)
    (a : ∀i≤k,∀j>r+↑i,j<6 → run x i j=run y i j) :
    Low (run x k) (run y k) := by
  intro j l
  induction k generalizing j with
  | zero => exact f _ l
  | succ k ih =>
    by_cases m : r+↑(k+1:Nat)<j
    · exact a _ (Nat.le_refl _) _ m l
    have g := ih (by omega) (fun i h=>a _ (by omega))
    rw [run,run,step,step,g _ (by omega),g _ l,g _ (by omega)]

theorem before (y : Row) :
    Low (run (probe y) 132) (run (load locked 143 y) 132) := by
  apply join (-183) (by decide)
  · intro j l;rw [probe,if_pos l]
  intro i l j m f
  rw [shadow _ (by omega),(pull _ _ _).2 _ (by omega) _ (by omega),locked,
    Gauge.below (low _) (high legal) l _ f]

theorem test : Low (altered pulse) pulse :=
  fun _ h=>by rw [altered,Rotor.Front.Pair.Compass.Growth.replace,if_neg (by omega)]

theorem compare (k : Nat) :
    Low (run (altered pulse) k) (run locked (132+k)) := by
  rw [locked,run_add]
  have a := approach (low _) (high legal)
  intro j l
  by_cases n : k≤8
  · rw [(Gauge.track test Gauge.edited n).west _ l,(Gauge.track a.1 a.2 n).west _ l]
  rw [show k=8+(k-8) by omega,run_add,run_add,
    (Cancel.Feedback.heldAfter (Gauge.renew test Gauge.edited) (by decide) _).1 _ l,
    (Cancel.Feedback.heldAfter (Gauge.renew a.1 a.2) (by decide) _).1 _ l]

def edit (y : Row) := altered (run (probe y) 132)

theorem upper (y : Row) (l : -51+↑k<j) :
    run (edit y) k j=run (altered pulse) k j := by
  apply light_cone
  intro i m _
  rw [edit,altered,altered,Rotor.Front.Pair.Compass.Growth.replace,
    Rotor.Front.Pair.Compass.Growth.replace,shadow _ (by omega),shadow _ (by omega),Gauge.deliver]

theorem western (y : Row) : Low (run (edit y) 11) (run (load locked 143 y) 143) := by
  change Low (run (edit y) 11) (run (load locked 143 y) (132+11))
  rw [run_add]
  apply join (-51) (by decide)
  · intro j l
    rw [edit,altered,Rotor.Front.Pair.Compass.Growth.replace,if_neg (by omega),before _ _ l]
  intro i w j s l
  rw [←run_add]
  rw [upper _ s,compare _ _ l,(pull _ _ _).2 _ (by omega) _ (by omega)]

theorem rearmed {y : Row} (c : Gauge.Clear y) : Marked (run (edit y) 11) y := by
  constructor
  · intro j l
    rw [western _ _ l,(pull _ _ _).1,splice]
    split
    · rfl
    rw [returns _ l,c j (by omega)]
  rw [Shield,Cancel.Feedback.Cascade.Stamp,
    Center.words_equal (y:=run (altered pulse) 11) (b:=6) (fun _ _=>upper _ (by omega))]
  exact (Cancel.Feedback.heldAfter (Gauge.renew test Gauge.edited) (by decide) 3).2

theorem suppressed (u : Code) (k : Nat) : ¬lit (run (edit (seed u)) k) := by
  by_cases l : k<11
  · rw [lit,upper _ (by omega),upper _ (by omega),upper _ (by omega),upper _ (by omega)]
    exact Gauge.silent test Gauge.edited _
  rw [show k=11+(k-11) by omega,run_add]
  exact (rearmed (clear u)).quiet _

theorem veto (h : Nat) (u : Code) :
    let z := seed (List.replicate h none++some false::u)
    let x := run z (143*h+132)
    first z (143*h+163) ∧ x 9=false ∧ first x 31 ∧
      Marked (run (altered x) 11) (seed u) ∧ ∀t,¬lit (run (altered x) t) := by
  have a := (result h false u).2.2.1 rfl
  dsimp only
  refine ⟨a,?_,?_,?_⟩
  · rw [run_add,(reach _ _).1,seed,push,shadow _ (by decide),Gauge.deliver]
    decide +kernel
  · constructor
    · rw [←run_add,show 143*h+132+31=143*h+163 by omega]
      exact a.1
    intro t w
    rw [←run_add]
    exact a.2 _ (by omega)
  rw [run_add,(reach _ _).1]
  exact ⟨rearmed (clear u),suppressed u⟩

theorem vetoAt {u : HiddenTile.Ivy.Fifo.Word} {h r : Nat}
    (e : u.length%2^(h+1)=2^h) (g : sample u r h=false) :
    let z := startAt u r
    let x := run z (143*h+132)
    first z (143*h+163) ∧ first x 31 ∧ x 9=false ∧
      run (altered x) 11 9=true ∧ ∀t,¬lit (run (altered x) t) := by
  rw [startAt,rank _ e,g]
  have f := veto h ((stream u r).drop (h+1))
  exact ⟨f.1,f.2.2.1,f.2.1,f.2.2.2.1.marker,f.2.2.2.2⟩

end Rule30.MovingReel.Ballot
