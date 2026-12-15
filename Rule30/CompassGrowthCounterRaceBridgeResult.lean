import Rule30.CompassGrowthCounterRaceBridgeCompanion

/-!
One-bit redirection between two complete legal histories.
At launch the station configurations coincide and the rows
agree everywhere except the observed DEC Y site. Erasing
the halt read runs the entire positive difference through
the same moving reader and then the unbounded growing loop.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Bridge
open ForwardLoom.Scale (detector)
open Queue.Tower.Sentry.Canal

def station (m : Nat) := mark .last (home (port m))
def contactRow (m x y : Nat) := run (physical m x y) (launch x)
def edited (m x y : Nat) (b : Bool) := Growth.replace (contactRow m x y) (port m) b

variable {m x y : Nat} {b : Bool}

theorem common (h : x<y) (l : y≤m) :
    watch (boot (port m)) (code.row (input m x y)) (launch x)=station m ∧
    watch (boot (port m)) (altCode.row (input m x y)) (launch x)=station m ∧
    simulation.Rel (down x x 0) (altCode.row (input m x y)) := by
  have g := lastX (installed (Nat.le_of_lt h) l)
  have q := compValid h (by omega : x≤m)
  have w := lastX q
  rw [altEncoded (by omega) l]
  rw [←start] at g w
  exact ⟨g.station,w.station,home _,enter q⟩

theorem edited_eq (h : x<y) (b : Bool) : edited m x y b=
    run (if b then companion m x y else physical m x y) (launch x) := by
  cases b
  · have e : contactRow m x y (port m)=false := by
      rw [contactRow,contact (by omega),decide_eq_false (by omega)]
    funext i
    rw [edited,Growth.replace]
    split
    · subst i;exact e.symm
    rfl
  exact (interchange h).2

theorem fork (h : x<y) (l : x≤m) (b : Bool) :
    let z := edited m x y b
    At (spend (if b then 0 else y-x) 0) (home (port m)) z ∧
    (watch (station m) z 1).pc=(if b then .stop else .pay) ∧
    (∀u,detector.fires (run z u) ↔ launch x+u=report m x ∧ b=true) := by
  dsimp only
  rw [edited_eq h]
  cases b
  · have a := valid (Nat.le_of_lt h) l
    have g := lastX a
    have w := (take a (by omega : 0<y-x)).actual
    rw [←start] at g w
    refine ⟨g.current,congrArg Watch.pc w,?_⟩
    intro u
    rw [if_neg (by decide),←run_add,Bridge.exact l (by omega)]
    simp [Nat.ne_of_lt h]
  have a := compValid h l
  have g := lastX a
  have w := (empty a).actual
  rw [←start] at g w
  refine ⟨g.current,congrArg Watch.pc w,?_⟩
  intro u
  rw [if_pos rfl,←run_add,compTrace h l]
  simp

theorem protectedFlight {v : Nat → Row} (h : x<y) (e : v 0=edited m x y b)
    (q : Sluice.Front v (port m) (flight m)) :
    (∀u≤flight m,¬detector.fires (v u)) ∧
    ∀u,detector.fires (run (v (flight m)) u) ↔ u=Relay.residual (budget m) ∧ b=true := by
  have a : Relay.Fresh (budget m) (depth m) (v 0) := by
    rw [e,edited_eq h]
    cases b
    · exact fresh (by omega)
    exact prepared h
  have w := Relay.robust a q
  dsimp only at w
  rw [e,←port,edited,Growth.replace,if_pos rfl] at w
  exact w

theorem redirect (h : x<y) (l : y≤m) (j : Nat) :
    let w := watch (boot (port m)) (altCode.row (input m x y)) (launch x)
    let z := Growth.replace (run (altCode.row (input m x y)) (launch x)) (port m) false
    let t := epoch x (y-x) j-launch x
    let c := back (direction j) (y-x+j) 0
    let f := reading (direction j) (origin (port m) (y-x) j) (y-x+j) 0
    watch w z t=mark c.pc f ∧ At c f (run z t) ∧ ¬detector.eventually z := by
  have a := valid (Nat.le_of_lt h) (by omega : x≤m)
  have v := growing a (by omega) j
  have e : launch x≤epoch x (y-x) j := by
    clear v
    induction j with
    | zero => unfold launch;rw [epoch];unfold visit;omega
    | succ j ih => rw [epoch];omega
  have g := (common h l).1
  rw [encoded (by omega) l] at g
  have w := v.station
  have f := v.current
  rw [←Nat.add_sub_of_le e,plus,g] at w
  rw [←Nat.add_sub_of_le e,run_add] at f
  dsimp only
  rw [(common h l).2.1,altEncoded (by omega) l,(interchange h).1]
  exact ⟨w,f,later (a.never (by omega)) _⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Bridge
