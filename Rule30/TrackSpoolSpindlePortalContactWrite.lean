import Rule30.TrackSpoolSpindlePortalContactBoard

/-!
Each generated release or continuation controls a physical update
at a reachable rank. A blank carry interval is recovered only at a
visit to that rank. The addressed storage pin may have either value.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Contact
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)
open HeadContact (Clear)
variable {x y : Row} {i m k : Nat} {a : Bool} {v : List Op}

def visit (v : List Op) (i : Nat) (a b : Bool) (m : Nat) :=
  atTime v i a b (2^i*m)
def old (m : Nat) (b : Bool) := value m ^^ b
def target (i : Nat) := Signal.head (rank i/2+1)
def before (i : Nat) (x : Row) := Ruler.frame x (rank i/2+1) (target i)
def after (i : Nat) (x : Row) := Ruler.frame x (rank i/2+2) (target i)
def guard (i : Nat) (stored stop : Bool) :=
  (decide (rank i%2=0) && stored) || (stop ^^ decide (rank i/2%2=1))

theorem sameHigh (h : Restart.Valid v (0,a)) (i : Nat) (b : Bool)
    (l : k≤Board.count v a) :
    Aligned (atTime v i a b k) (clock.phase k) (ray i+1) := by
  intro z g u
  have r := line h i l z (by omega) u
  rw [atTime,matching _ _ _ _ _ _ (by omega)]
  rw [atTime,matching _ _ _ _ _ _ (by omega)] at r
  exact r

theorem launch (h : Restart.Valid v (0,a)) (b : Bool) (l : 2^i*m≤Board.count v a) :
    let x := visit v i a b m
    Signal.Ready x ∧ Clear x (-2) (rank i) ∧
    x (ray i)=old m b ∧ Signal.emitted x=decide (Board.count v a=2^i*m) := by
  obtain ⟨p,c,u⟩ := active i m
  have q := west i
  have f := sameHigh h i b l
  have r : Signal.Ready (visit v i a b m) :=
    ⟨(f _ (by omega) (by decide)).trans p.1,(f _ (by omega) (by decide)).trans p.2⟩
  dsimp only
  refine ⟨r,?_,?_,?_⟩
  · intro z s t
    have w := (bounds i).2.2
    exact (f z (by omega) (by omega)).trans (c z s t)
  · have e := (line h i l _ (by omega : ray i-1≤ray i) (by omega)).trans u
    cases b
    · rw [old,Bool.xor_false];exact e
    have d : visit v i a true m (ray i)≠atTime v i a false (2^i*m) (ray i) :=
      (difference v i a _).1
    rw [old,←e]
    exact (show ∀x y : Bool,x≠y → x=(y ^^ true) by decide) _ _ d
  have g := (supplies h).1.control l
  rw [initial,←Ruler.add] at g
  rw [Signal.emitted,HeadPilot.tick,Ruler.origin,show (-1:Int)+1=0 by decide,
    show (-1:Int)+2=1 by decide,localRule,r.2,visit,atTime,
    matching _ _ _ _ _ 0 (by omega),matching _ _ _ _ _ 1 (by omega),g]
  by_cases w : 2^i*m<Board.count v a
  · simp [w,show Board.count v a≠2^i*m by omega]
  simp [w,show Board.count v a=2^i*m by omega]

theorem update (p : Signal.Ready x) (c : Clear x (-2) (rank i)) :
    after i x=(before i x ^^ guard i (x (ray i)) (Signal.emitted x)) := by
  let d := rank i/2
  have t := Signal.step x d
  rw [Signal.pass (d:=d) p (c.short (by unfold d;omega)),Signal.through] at t
  have u : Ruler.frame x (d+1) (Signal.side d)=(decide (rank i%2=0) && x (ray i)) := by
    by_cases l : rank i%2=0
    · have e := (bounds i).1
      have f : rank i=2*d := by unfold d;omega
      rw [f] at c
      rw [Signal.stored p c (by omega),decide_eq_true l,Bool.true_and,
        (bounds i).2.2,f,show Signal.side d=(-2:Int)-↑(2*d:Nat) by unfold Signal.side Signal.head;omega]
    rw [decide_eq_false l,Bool.false_and]
    exact Signal.empty p (c.short (by unfold d;omega))
  rw [u] at t
  exact t

theorem write (h : Restart.Valid v (0,a)) (b : Bool) (l : 2^i*m≤Board.count v a) :
    let x := visit v i a b m
    after i x=(before i x ^^ guard i (old m b) (decide (Board.count v a=2^i*m))) := by
  obtain ⟨p,c,u,r⟩ := launch h b l
  rw [←u,←r]
  exact update p c

end Contact

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
