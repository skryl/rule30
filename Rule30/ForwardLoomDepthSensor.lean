import Rule30.ForwardLoomDepthScript

/-! One length-only reference and contact time. The only
content-dependent data besides the exact raw Queue and its
earlier boundary pairs are the translated individual U bits. -/
namespace Rule30.SparseTag.Depth
open ForwardLoom.Escort (Gate)
open ForwardLoom.Balance (Station record)
open ForwardLoom.Scale (detector)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Fast (shape)
open Focus.Path (state elapsed seed)
open Duel (terms)

def gate (N : Nat) (xs : Bits) : Gate where
  work := record xs
  limit := 2*(N/14)
  ref := basis (reference N)
  address := address (reference N)
  age := age (reference N)

def plan (N : Nat) (xs : Bits) : Station where
  toGate := gate N xs
  reserve := max (Duel.budget N) (gate N xs).ticks
  fits := Nat.le_max_right _ _

def code := Station.code (fun w => plan w.length (decode w))
  (↑(Rotor.Front.Pair.Compass.Queue.Fast.raw program).length+2)

variable (m n : Nat) (b : Bool)

def station := plan (size m n) (terms m n)
def entry := launch 0 (raw m n b)
def start := (station m n).start (entry m n b)
def edit := (station m n).edited (entry m n b)
def clock := (station m n).clock (entry m n b) (Focus.power
  (Rotor.Front.Pair.Compass.Queue.Fast.raw program))

private theorem room (q : Rotor.Front.Pair.Compass.Queue.Fast.Clock) (r : Int)
    (h : Focus.origin q r) (e : Nat) : Focus.origin (Focus.age q e) r :=
  ⟨h.1,fun i hi => Focus.blank q r h (q.P*e) i hi⟩

theorem encoded : code.row (raw m n b)=start m n b := by
  rw [code,Station.encoded]
  · rw [decoded,length];rfl
  rw [decoded,length]
  exact room _ _ (Focus.room (Rotor.Front.Pair.Compass.Queue.Fast.raw program))
    (shift (middle m n))

theorem loaded : (clock m n b).Loaded program :=
  (Station.table _ _ _ _).trans (Focus.agedLoaded _ _ (Focus.literal _))

theorem moving (i : Nat) (h : Focus.Path.live program (raw m n b) (i+1)) :
    let c := clock m n b
    let u := elapsed program (raw m n b) i
    let s := state program (raw m n b) i
    c.State s u ∧ c.parse (c.row u) (3*i) s.tape=true ∧
      ∃ t,0<t ∧ (∀ d,c.RawMove (shape program) (c.row u) d ↔ d=t) ∧
        u+t=elapsed program (raw m n b) (i+1) ∧ c.State (CTS.next s) (u+t) :=
  Focus.Path.move (loaded m n b) rfl h

theorem contact :
    let c := clock m n b
    let t := (station m n).ticks
    let r := (station m n).point
    let a := address (middle m n)
    c.x=start m n b ∧ c.tap (a+1)+↑t=r ∧
    run c.x t r=c.row (age (middle m n)) (c.tap (a+1)) ∧
    (∀u≤t+(station m n).reserve,¬detector.fires (run c.x u)) :=
  Station.actual (station m n) (entry m n b)
    (Focus.power (Rotor.Front.Pair.Compass.Queue.Fast.raw program))

theorem single (i : Int) :
    edit m n b i≠run (start m n b) (station m n).ticks i ↔ i=(station m n).point :=
  Station.changed ..

end Rule30.SparseTag.Depth
