import Rule30.CompassQueueFlareProbeCode

/-! Read the live state on the reporting orbit after any number
of data commands. Before the first command the one-bit probe has
already selected one of two distinct physical packets. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.ProbePlan
open CTS (Program)
open ForwardLoom.Switch (Command applyTo build)
open ForwardLoom.Switch.Probe (value)

variable {p : Program} (s : ProbePlan p) (e : Nat)

def center (v : List Command) := ForwardLoom.Toggle.atSite
  (ForwardLoom.Switch.front (ForwardLoom.Switch.coast s.ops.length) (build v))
def reading := run (s.start e) s.ticks s.tap
def dataTick := s.ticks+15+312*(1+s.ticks+s.extra)

theorem before (u v : List Command) (h : s.script=u++v) :
    let i := s.center v
    let y := run (s.start e) (s.ticks+15+312*u.length)
    let z := u.foldl applyTo (value (s.reading e))
    y (i+4)=decide (z=.first) ∧ y (i+2)=decide (z=.third) := by
  have a := s.enough
  dsimp only [reading,start,center,tap,ticks,ForwardLoom.Switch.Probe.line,
    ForwardLoom.Switch.Probe.panel]
  rw [ForwardLoom.Switch.Probe.contacted,ops,h]
  rw [ops,h,ticks] at a
  exact ForwardLoom.Switch.Probe.observe _ _ u v a

theorem sampled :
    let i := s.center s.script
    let y := run (s.start e) (s.ticks+15)
    y (i+4)=s.reading e ∧ y (i+2)=false := by
  have g := s.before e [] s.script rfl
  dsimp only [List.length_nil,Nat.mul_zero,Nat.add_zero,List.foldl_nil] at g
  dsimp only
  rw [g.1,g.2]
  cases s.reading e <;> decide

theorem current (u v : List Command) (h : s.commands=u++v) :
    let i := s.center v
    let y := run (s.start e) (s.dataTick+312*u.length)
    let z := u.foldl applyTo (s.init (decide (s.reading e=s.sense)))
    y (i+4)=decide (z=.first) ∧ y (i+2)=decide (z=.third) := by
  have g := s.before e (s.normalize::(s.hold++u)) v
    (by rw [script,h,List.cons_append,List.append_assoc])
  have d : decide (value (s.reading e)=value s.sense)=decide (s.reading e=s.sense) := by
    cases s.reading e <;> cases s.sense <;> decide
  have a : s.hold.length=s.ticks+s.extra := List.length_replicate
  rw [List.length_cons,List.length_append,a,
    show s.ticks+15+312*(s.ticks+s.extra+u.length+1)=s.dataTick+312*u.length by
      unfold dataTick;omega,
    List.foldl_cons,List.foldl_append,s.neutral,applyTo,normalize,d] at g
  exact g

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.ProbePlan
