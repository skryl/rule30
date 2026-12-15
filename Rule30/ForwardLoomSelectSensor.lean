import Rule30.ForwardLoomSelectPhase

/-! The same fixed compiler covers all spacings and arbitrary
interior records. The reserve uses only chronological length. -/
namespace Rule30.SparseTag.Select
open ForwardLoom.Escort (Gate)
open ForwardLoom.Balance (Station)
open ForwardLoom.Scale (detector)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Fast (shape)
open Focus.Path (state elapsed seed)

variable (d : Nat) (xs : Line) (b : Bool)

def gate : Gate where
  work := ForwardLoom.Select.word xs
  limit := ForwardLoom.Select.limit xs.length
  ref := basis d xs
  address := address d xs
  age := age d xs

theorem bound : (gate d xs).ticks≤Duel.budget (size d xs) := by
  change (seed program).P*age d xs≤_
  rw [ageEq,Duel.budget,←length d xs true]
  exact Couple.bounded target (raw d xs true) (index d xs) (deadline (raw d xs true).length+3)
    (by rw [length];unfold index deadline extra;have := (lower d xs).2.2;omega)

def station : Station where
  toGate := gate d xs
  reserve := Duel.budget (size d xs)
  fits := bound d xs

def entry := launch 0 (raw d xs b)
def start := (station d xs).start (entry d xs b)
def edit := (station d xs).edited (entry d xs b)
def clock := (station d xs).clock (entry d xs b) (Focus.power
  (Rotor.Front.Pair.Compass.Queue.Fast.raw program))

def code := Station.code (fun w => station (Lift.depth w) (decode w))
  (↑(Rotor.Front.Pair.Compass.Queue.Fast.raw program).length+2)

private theorem room (q : Rotor.Front.Pair.Compass.Queue.Fast.Clock) (r : Int)
    (h : Focus.origin q r) (e : Nat) : Focus.origin (Focus.age q e) r :=
  ⟨h.1,fun i hi => Focus.blank q r h (q.P*e) i hi⟩

theorem encoded : code.row (raw d xs b)=start d xs b := by
  rw [code,Station.encoded]
  · rw [(decoded ..).1,(decoded ..).2];rfl
  rw [(decoded ..).1,(decoded ..).2]
  exact room _ _ (Focus.room (Rotor.Front.Pair.Compass.Queue.Fast.raw program))
    (shift d xs)

theorem loaded : (clock d xs b).Loaded program :=
  (Station.table _ _ _ _).trans (Focus.agedLoaded _ _ (Focus.literal _))

theorem moving (i : Nat) (h : Focus.Path.live program (raw d xs b) (i+1)) :
    let c := clock d xs b
    let u := elapsed program (raw d xs b) i
    let s := state program (raw d xs b) i
    c.State s u ∧ c.parse (c.row u) (3*i) s.tape=true ∧
      ∃ t,0<t ∧ (∀ k,c.RawMove (shape program) (c.row u) k ↔ k=t) ∧
        u+t=elapsed program (raw d xs b) (i+1) ∧ c.State (CTS.next s) (u+t) :=
  Focus.Path.move (loaded d xs b) rfl h

theorem actual :
    let c := clock d xs b
    let t := (station d xs).ticks
    let r := (station d xs).point
    let a := address d xs
    c.x=start d xs b ∧ c.tap (a+1)+↑t=r ∧
    run c.x t r=c.row (age d xs) (c.tap (a+1)) ∧
    (∀u≤t+Duel.budget (size d xs),¬detector.fires (run c.x u)) :=
  Station.actual (station d xs) (entry d xs b)
    (Focus.power (Rotor.Front.Pair.Compass.Queue.Fast.raw program))

theorem single (i : Int) :
    edit d xs b i≠run (start d xs b) (station d xs).ticks i ↔ i=(station d xs).point :=
  Station.changed ..

end Rule30.SparseTag.Select
