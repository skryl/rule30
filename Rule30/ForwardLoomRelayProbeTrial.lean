import Rule30.CompassQueueFlareProbeObserve
import Rule30.ForwardLoomRelayAllRead

/-! A single edited cell at launch interchanges the possible
inputs to the controller. Neither timing nor any command changes.
The diagnostic is independent of the source program. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.ProbePlan
variable {p : CTS.Program} (s : ProbePlan p) (e : Nat)

def edit := Copy.flip (run (s.start e) s.ticks) s.tap

theorem trial :
    let r := decide (s.reading e=s.sense)
    (s.outcome (!r)=.first → first (s.edit e) (s.signal-s.ticks)) ∧
    (s.outcome (!r)≠.first → ¬rings (s.edit e)) := by
  let d := e+2^(s.address+1)
  have flipRead : s.reading d=(!s.reading e) := by
    rw [reading,show d=e+2^(s.address+1) from rfl,←s.flip,Copy.flip,if_pos rfl]
    rfl
  have a : decide (s.reading d=s.sense)=(!decide (s.reading e=s.sense)) := by
    rw [flipRead]
    cases s.sense <;> cases s.reading e <;> decide
  have g := s.report d
  dsimp only
  rw [←a,edit,s.flip]
  have bound : s.ticks≤s.signal := by rw [signal];omega
  constructor
  · intro h
    obtain ⟨yes,no⟩ := g.1 h
    constructor
    · rw [←run_add,Nat.add_sub_of_le bound]
      exact yes
    intro j b
    rw [←run_add]
    exact no _ (by omega)
  rintro h ⟨j,m⟩
  exact g.2 h ⟨s.ticks+j,by rw [run_add];exact m⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.ProbePlan
