import Rule30.QueueVetoDeliveryStage

/-! Extend an arbitrary moving clock at a particular physical tick.
The full head and second-symbol ranks are recalculated on the fitted
row. All rays east of the head, including its program, are unchanged. -/
namespace Rule30.QueueVeto.Delivery
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal hiding First
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)

structure Job where
  c : Clock
  dyad : ∀k, c.P*2^k%13≠0
  i : Nat
  t : Nat
  a : Bool
  b : Bool

namespace Job
variable (w : Job)

def stage : Stage where
  x := frame w.c.x w.t
  r := w.c.tap (w.i+1)
  T := w.c.P*2^(w.i+1)
  flips := by
    have e := Ruler.front (w.c.change (w.i+1)) w.t
    rwa [Clock.row,←Ruler.add,Nat.add_comm,Ruler.add] at e
  a := w.a
  b := w.b

def seed := Copper.stitch w.c.x w.stage.plate (w.stage.r+1) w.t
def atWire := w.t+w.stage.endAt
def station := w.stage.j-31+↑w.atWire
def floor := w.station-41*↑w.atWire

theorem inside : w.stage.r<w.c.d := by
  apply Int.lt_of_not_ge
  intro v
  exact (w.c.change (w.i+1)).1 (w.c.fixed _ _ v)

theorem upper (i : Int) (h : w.stage.r<i) : w.seed i=w.c.x i :=
  Copper.upper _ _ _ _ _ (by omega)

theorem actual : frame w.seed w.t=w.stage.plate := by
  funext i
  by_cases h : w.stage.r<i
  · rw [seed,Ruler.same (Copper.upper _ _ _ _) _ _ (by omega),w.stage.above _ h]
    rfl
  exact Copper.lower _ _ _ _ _ (by omega)

theorem panel : Coupler.Panel (run w.seed w.atWire) w.station := by
  have e := w.stage.panel
  rw [←w.actual,←Ruler.add,←atWire] at e
  constructor
  · intro i
    rw [station,show w.stage.j-31+↑w.atWire-↑i=w.stage.j-31-↑i+↑w.atWire by omega]
    exact e.1 _
  intro i h
  rw [station,show w.stage.j-31+↑w.atWire+1+↑i=w.stage.j-31+1+↑i+↑w.atWire by omega]
  exact e.2 _ h

theorem safe : w.floor≤w.c.d := by
  have h := w.stage.distances
  have u := w.inside
  unfold floor station;omega

def clock : Clock where
  x := w.seed
  d := w.c.d
  P := w.c.P
  E := w.c.E
  B k := Copper.locate w.seed w.c.d w.floor (w.c.P*2^k)
  H i l := by
    have b (j : Int) (a : w.c.d≤j) : w.seed j=w.c.x j :=
      w.upper j (Int.lt_of_lt_of_le w.inside a)
    rw [Ruler.same b _ _ l,b _ l,w.c.H _ l]
  L k := Copper.found (Copper.rewound w.panel.1) w.safe (w.dyad k)

theorem loaded {p : CTS.Program} (a : Queue.Binary.Loaded w.c p) :
    Queue.Binary.Loaded w.clock p := by
  apply Eq.trans _ a
  unfold Queue.Binary.table
  apply congrArg List.ofFn
  funext i
  exact w.upper (w.c.d+↑i.val) (by have := w.inside;omega)

theorem taps : w.clock.tap (w.i+1)=w.stage.r ∧ w.clock.tap (w.i+2)=w.stage.l := by
  have e (k : Nat) : Rightmost (frame w.stage.plate (w.c.P*2^k))
      w.stage.plate (w.clock.tap k) := by
    have f := Ruler.front (w.clock.change k) w.t
    rw [Clock.row,←Ruler.add,Nat.add_comm,Ruler.add] at f
    rw [←w.actual]
    exact f
  refine ⟨(e (w.i+1)).unique w.stage.changed.1,?_⟩
  have g := e (w.i+2)
  rw [show w.i+2=w.i+1+1 by omega,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two] at g
  exact g.unique w.stage.changed.2

theorem output : run w.seed w.atWire (w.station+31)=value w.a w.b := by
  have p := w.stage.path.output
  change frame w.stage.plate w.stage.endAt w.stage.j=_ at p
  rw [←w.actual,←Ruler.add,←atWire] at p
  rw [station,show w.stage.j-31+↑w.atWire+31=w.stage.j+↑w.atWire by omega]
  exact p

end Job
end Rule30.QueueVeto.Delivery
