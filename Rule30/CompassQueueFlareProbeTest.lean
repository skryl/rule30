import Rule30.CompassQueueFlareProbeAge

/-! A prescribed launch seeds an arbitrary list of three-state
operations. The selected tape head is not a controller argument. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare
open Pulse (Word)
open CTS (Program)
open ForwardLoom.Switch (Command applyTo)
open Couple (Register)
open Focus.Path (seed)

structure ProbePlan (p : Program) where
  age : Nat
  address : Nat
  init : Bool → Register
  commands : List Command
  extra : Nat

namespace ProbePlan
variable {p : Program} (s : ProbePlan p)

def ticks := (seed p).P*s.age
def sense := Focus.sense (seed p) s.address
def normalize : Command := fun z => s.init (decide (z=ForwardLoom.Switch.Probe.value s.sense))
def hold := List.replicate (s.ticks+s.extra) (id : Command)
def script := s.normalize::(s.hold++s.commands)
def ops := ForwardLoom.Switch.build s.script
def tap := ForwardLoom.Switch.Probe.pin s.ops
def signal := s.ticks+31+21736*(1+(s.ticks+s.extra)+s.commands.length)
def outcome (b : Bool) := s.commands.foldl applyTo (s.init b)
def start (e : Nat) := ForwardLoom.Switch.Probe.line s.ops (seed p) e s.age (s.address+1)
def clock (e : Nat) := ForwardLoom.Switch.Probe.clock s.ops s.ticks
  (Focus.age (seed p) e) (s.address+1) (Focus.power (Fast.raw p))

theorem size : s.ops.length=4*(1+(s.ticks+s.extra)+s.commands.length) := by
  rw [ops,ForwardLoom.Switch.length,script,List.length_cons,List.length_append,
    hold,List.length_replicate]
  omega

theorem enough : ForwardLoom.Switch.Probe.Enough s.ops s.ticks := by
  rw [ForwardLoom.Switch.Probe.Enough,size]
  omega

theorem neutral (z : Register) : s.hold.foldl applyTo z=z := by
  unfold hold
  induction s.ticks+s.extra with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.foldl_cons]
    exact ih

theorem effect (b : Bool) :
    s.ops.foldl ForwardLoom.Switch.act (ForwardLoom.Switch.Probe.value b)=
      s.outcome (decide (b=s.sense)) := by
  have e : (ForwardLoom.Switch.Probe.value b=ForwardLoom.Switch.Probe.value s.sense) ↔
      b=s.sense := by
    cases b <;> cases s.sense <;> decide
  have d : decide (ForwardLoom.Switch.Probe.value b=ForwardLoom.Switch.Probe.value s.sense)=
      decide (b=s.sense) := decide_eq_decide.mpr e
  rw [ops,ForwardLoom.Switch.effect,script,List.foldl_cons,List.foldl_append,
    neutral,applyTo,normalize,d,outcome]

theorem time : ForwardLoom.Switch.Probe.due s.ops s.ticks+16=s.signal := by
  unfold ForwardLoom.Switch.Probe.due ForwardLoom.Switch.duration ForwardLoom.Switch.coast
  rw [size,signal]
  omega

variable (e : Nat)

theorem loaded : (s.clock e).Loaded p :=
  (ForwardLoom.Switch.Probe.table s.ops s.ticks (Focus.age (seed p) e) (s.address+1)
    (Focus.power (Fast.raw p)) _).trans (Focus.agedLoaded _ _ (Focus.literal p))

theorem position : (s.clock e).tap (s.address+1)+↑s.ticks=s.tap := by
  rw [clock,ForwardLoom.Switch.Probe.selected,ForwardLoom.Switch.Probe.origin,Int.sub_add_cancel]
  rfl

theorem flip : Copy.flip (run (s.start e) s.ticks) s.tap=
    run (s.start (e+2^(s.address+1))) s.ticks :=
  ForwardLoom.Switch.Probe.exchange _ _ _ _ _ s.enough

theorem contact :
    run (s.start e) s.ticks s.tap=(s.clock e).row s.age ((s.clock e).tap (s.address+1)) := by
  rw [Fast.Clock.row,Ruler.frame,show (s.clock e).P*s.age=s.ticks from rfl,position]
  rfl

theorem prior (t : Nat) (l : t<s.ticks+15) : ¬lit (run (s.start e) t) :=
  ForwardLoom.Switch.Probe.dark _ _ _ s.enough t l

theorem report :
    let a := s.outcome (decide (run (s.start e) s.ticks s.tap=s.sense))
    (a=.first → first (s.start e) s.signal) ∧
    (a≠.first → ¬rings (s.start e)) := by
  dsimp only [start,ForwardLoom.Switch.Probe.line,ForwardLoom.Switch.Probe.panel]
  rw [←time,tap,ticks,ForwardLoom.Switch.Probe.contacted,←effect]
  exact ForwardLoom.Switch.Probe.report _ _ _ s.enough

theorem head (v : Word) (h : e+s.age=launch s.address v) :
    run (s.start e) s.ticks s.tap=s.sense ↔ v.head?=some true := by
  have g := Key.head (c:=Focus.age (seed p) e) (n:=s.age) (j:=s.address) (w:=v) h
  rw [Focus.polarity,Focus.location,Focus.aged] at g
  rw [start,tap,ticks,ForwardLoom.Switch.Probe.real]
  exact g

end ProbePlan
end Rule30.Rotor.Front.Pair.Compass.Queue.Flare
