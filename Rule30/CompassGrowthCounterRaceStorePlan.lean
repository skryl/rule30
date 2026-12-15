import Rule30.CompassGrowthCounterRaceStore

/-!
Keep the same machine and the same absolute Y visits. Remove all
X refill probes from the input. The remaining lower schedule has
exactly one probe per nonempty numeral prefix and an end probe.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store
open Stop (detector)

def probes (m y : Nat) : List Nat :=
  if h : y=0 then [m] else (m+y)::probes (restart m y) (y/13)
termination_by y
decreasing_by omega

def plan (y : Nat) := probes 2 y
def rest (m y : Nat) := if y=0 then [] else probes (restart m y) (y/13)

theorem unfold_probes (m y : Nat) : probes m y=(m+y)::rest m y := by
  rw [probes,rest]
  split
  · rename_i h;rw [h,Nat.add_zero]
  rfl

theorem count (m y : Nat) : (Division.probes m y).length=2*(probes m y).length-1 := by
  induction y using Nat.strongRecOn generalizing m with
  | ind y ih =>
    rw [Division.probes,probes]
    split
    · rfl
    have f := ih (y/13) (by omega) (restart m y)
    have e : 0<(probes (restart m y) (y/13)).length := by rw [unfold_probes];simp
    simp only [List.length_cons];omega

variable {p s m y : Nat}

theorem opened (a : alignment m) (p y : Nat) :
    openAt p (finish p (m+y)) (restart m y) := by
  unfold openAt alignment restart finish visit lastX refill
  unfold alignment at a
  constructor <;> omega

theorem spaced (a : openAt p s m) (y : Nat) : Spaced p s (probes m y) := by
  induction y using Nat.strongRecOn generalizing s m with
  | ind y ih =>
    rw [probes]
    split
    · exact ⟨a.2,True.intro⟩
    exact ⟨first_ok a y,ih (y/13) (by omega) (opened a.1 p y)⟩

theorem planned (p y : Nat) : Spaced p (meet p) (plan y) := spaced (begin_at p) y

theorem labels (a : alignment m) (y : Nat) :
    (∃ n∈probes m y,send (phase n)=true) ↔ Bad y := by
  induction y using Nat.strongRecOn generalizing m with
  | ind y ih =>
    rw [probes]
    split
    · rename_i e
      simp [e,cold a,zero_good]
    rw [bad y,←ih (y/13) (by omega) (opened a 0 y).1,←flag a]
    simp

theorem behavior (p x y : Nat) :
    detector.eventually ((code p plan).row (Growth.input x y)) ↔ x≠p ∨ Bad y := by
  rw [Cascade.behavior _ _ _ _ (planned p y)]
  exact or_congr Iff.rfl (labels (begin_at p).1 y)

theorem correct (p x y : Nat) :
    Halts (Two.step (program p)) (Two.stopped (program p)) (test p 0 x y) ↔
      detector.eventually ((code p plan).row (Growth.input x y)) :=
  (sourceHalts p x y).trans (behavior p x y).symm

def edge (p : Nat) := head (p+1)+2

theorem blank (p x : Nat) (v : List Nat) : Blank (board p x v) (edge x) := by
  intro j l
  exact Cascade.blank p x v j (by unfold edge at l;omega)

def Stage (p s m y : Nat) (z : Row) :=
  Gate p s m (m+y) (rest m y) (run z s)

theorem Stage.zero {z : Row} (a : Stage p s m y z) {i : Nat}
    (h : s≤visit p i) (l : i≤m+y) :
    run z (visit p i+1) 6=decide (i≠m+y) := by
  have f := (a.ready.raw h l).1
  rw [look,←run_add,Nat.add_sub_of_le h,Feedback.zero] at f
  rw [run]
  exact (by decide : ∀ u v : Bool,(!u)=v → u=(!v)) _ _ f |>.trans (by simp)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store
