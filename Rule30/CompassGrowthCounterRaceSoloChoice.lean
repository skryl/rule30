import Rule30.CompassGrowthCounterRaceSoloLocal

/-!
A sample at distance d can cause both an early Y-zero
test and a different quotient deadline. The implication
from that Y-zero bit to the whole remaining head trajectory
holds for an arbitrary row at the sample, provided the same
moving bit is responsible. No future observation is supplied.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo
variable {p s m y d u : Nat} {r : Option (Fin 13)} {z : Row}

def scan (d : Nat) : Head := ⟨d,.scan (dial d) 0⟩

theorem timing (h : 0<d) (p m : Nat) :
    sampleTime p m d=launch p m+crossing (12+d) := by
  unfold sampleTime launch crossing distance;omega

theorem visiting (a : Pass p s m y r z) (h : 0<d) (b : 12+d≤y) :
    roam (arm dock) (run z (launch p m)) (crossing (12+d))=scan d := by
  have f := track a (by omega) 0 (crossing (12+d))
  rw [Nat.zero_add,flight,if_pos (Nat.zero_le _),←armed,flight,if_pos
      (by unfold crossing distance;omega),whereAt (by omega)] at f
  simpa [distance,scan,Nat.add_sub_cancel_left] using f

theorem turnOn {w : Row} (h : 0<d) (g : changed (dial d) (w (site d))=true) :
    next (scan d) w=returnAt (12+d) 1 := by
  have e : distance (12+d)=d := by unfold distance;omega
  have f := amount_eq (y:=12+d) (by omega)
  rw [e] at f
  simp only [next,scan,gait,g,and_self,if_true,f,returnAt,
    if_pos (show 1<delayAt (12+d) by unfold delayAt;omega),e]
  rfl

theorem turnOff {w : Row} (g : changed (dial d) (w (site d))=false) :
    next (scan d) w=⟨d,.scan (dial d) 1⟩ := by
  simp only [next,scan,gait,g,Bool.false_eq_true,and_false,if_false]
  rfl

theorem reroute {w : Row} (h : 0<d) (g : changed (dial d) (w (site d))=true)
    (q : 0<u) : roam (scan d) w u=returnAt (12+d) u := by
  cases u with
  | zero => omega
  | succ u =>
    induction u with
    | zero => exact turnOn h g
    | succ u ih => rw [roam,ih (by omega),advance]

theorem remaining (p m i : Nat) (h : 0<d) :
    sampleTime p m d<date p m (12+d) i ∧
    crossing (12+d)+(date p m (12+d) i-sampleTime p m d)=153+143*((12+d)/13)+143*i := by
  unfold date sampleTime crossing distance visit refill
  constructor <;> omega

theorem retimed {w : Row} (h : 0<d) (g : changed (dial d) (w (site d))=true)
    (p m i : Nat) :
    roam (scan d) w (date p m (12+d) i-sampleTime p m d)=readAt (12+d) i := by
  have v := remaining p m i h
  rw [reroute h g (by omega),readAt,if_neg (by omega),←v.2,flight,if_neg (by omega),
    Nat.add_sub_cancel_left]

def overwrite (w : Row) (d : Nat) := Growth.replace w (site d) (!(expected (dial d)))

theorem choice (a : Pass p s m y r z) (h : 0<d) (b : 12+d≤y) :
    let w := run z (sampleTime p m d)
    let v := overwrite w d
    run v d 5=true ∧
    (∀ i≤(12+d)/13,here (roam (scan d) v (date p m (12+d) i-sampleTime p m d))=
      decide (i=(12+d)/13)) ∧
    (12+d<y → run w d 5=false ∧ next (scan d) w=⟨d,.scan (dial d) 1⟩) := by
  let w := run z (sampleTime p m d)
  have g : changed (dial d) (overwrite w d (site d))=true := by
    simp [overwrite,Growth.replace,changed]
  refine ⟨?_,fun i u => ?_,fun t => ?_⟩
  · simp only [overwrite,relay a b,changed]
    simp
  · exact congrArg here (retimed h g p m i) |>.trans (sees u)
  have f : changed (dial d) (w (site d))=false := (seen a b).trans
    (decide_eq_false (Nat.ne_of_lt t))
  exact ⟨(projected a b).trans f,turnOff f⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo
