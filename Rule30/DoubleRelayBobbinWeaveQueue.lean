import Rule30.DoubleRelayBobbinWeaveCompiler
import Rule30.CompassQueueEncoding

/-! The standard moving Queue interpreter on a single finite patch
between two blank exteriors. The reader uses external moving
positions and has no bound on the number of sweeps. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.QueueRun
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line config)
set_option Elab.async false

def source (m : Machine) := program m.compile
def install (m : Machine) := Queue.code (source m)
def seed (m : Machine) (w : Word) := (install m).row (input w)
def report (m : Machine) (x : Row) :=
  ∃t u,Queue.Report 8 (Queue.data (source m)).length x t u

def encoding (m : Machine) : Encoding :=
  {install m with start:=(install m).start ∘ input,data:=(install m).data ∘ input}

theorem blank (m : Machine) :
    (encoding m).left.bits=[false] ∧ (encoding m).right.bits=[false] := ⟨rfl,rfl⟩

private theorem pre (e : Encoding) (f : Word → Word) (w : Word) :
    ({e with start:=e.start ∘ f,data:=e.data ∘ f} : Encoding).row w=e.row (f w) := rfl

theorem installed (m : Machine) (w : Word) : (encoding m).row w=seed m w :=
  pre (install m) input w

theorem decoded (m : Machine) (w : Word) :
    report m (seed m w) ↔ Stops m.compile (false,w) :=
  (Queue.observer (source m) (input w)).symm

theorem exhausted (m : Machine) (w : Word) :
    report m ((encoding m).row w) ↔ ∃k,(m.state (false,w) k).2=[] := by
  rw [installed,decoded,Machine.terminal]

def time (m : Machine) (w : Word) := clock m.compile (false,w)

theorem reached (m : Machine) (w : Word) (k : Nat) :
    config (source m) (input w) (time m w k)=start m.compile (m.state (false,w) k) :=
  m.reached (false,w) k

theorem tape (m : Machine) (w : Word) (k : Nat) :
    line (source m) (input w) (time m w k)=input (m.state (false,w) k).2 :=
  congrArg CTS.Config.tape (reached m w k)

theorem control (m : Machine) (w : Word) (k : Nat) :
    (config (source m) (input w) (time m w k)).phase=slot (m.state (false,w) k).1 :=
  congrArg CTS.Config.phase (reached m w k)

end Rule30.DoubleRelay.Bobbin.Weave.QueueRun
