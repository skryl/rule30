import Rule30.MarchMaskFit

namespace Rule30.MovingReel.March.Mask
open Drive (Command)
open Cache (keep)
open Echo (Segment Has Runs West route field Agree)
open Duo (live)
open Center.Reverse (word)
open ForwardLoom.Braid (view view_run)
set_option maxRecDepth 10000
set_option maxHeartbeats 5600000
set_option Elab.async false

variable {p q z : Row} {a b c d v : Bool} {n i : Nat}
open Toggle (pad model sense result head cmd cargo payload orders sameHead strip operating)

open Log (Tape Diff)
variable {x y : Tape} {k : Nat}

/-! The first unequal mask is the first unequal physically generated
command, for any fixed gate program and inputs. -/
def stream (f : Gates) (x : Tape) (n : Nat) (a b : Bool) :=
  Tap.raw (seed f x n a b) (plan f)
def sample (f : Gates) (x : Tape) (n : Nat) (a b : Bool) (t : Nat) : Tape :=
  fun i=>run (seed f x n a b) t (pos i+t)

theorem split (f : Gates) (a b : Bool) (w : Diff x y k) (l : k<n) (t : Nat) :
    Diff (sample f x n a b t) (sample f y n a b t) k ∧
    Diff (stream f x n a b) (stream f y n a b) k := by
  have d := launch f a b w l
  have c := d.move t
  refine ⟨⟨fun i g=>c.2 (pos i+t) (by unfold pos;omega),c.1⟩,
    ?_,(atSite f a b w l).1⟩
  intro i g
  rw [stream,stream,Tap.mark,Tap.mark]
  apply (d.move _).2
  have v := clock f i
  unfold pos
  rw [show (plan f i).delay=0 from rfl]
  omega

end Rule30.MovingReel.March.Mask
