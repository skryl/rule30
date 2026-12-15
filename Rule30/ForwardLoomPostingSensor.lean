import Rule30.ForwardLoomPostingPhase

/-! Chronological length supplies every control parameter.
Only the literal interior tokens program the pulse operations.
No selection bit enters the script. -/
namespace Rule30.SparseTag.Posting
open Offset (width pair fields raw length central representative chosen center source)
open ForwardLoom.Escort (Gate adjust_score)
open Offset (depth amount direct selected recovery)
open ForwardLoom.Balance (Station)
open ForwardLoom.Scale (detector)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Fast (shape)
open Focus.Path (state elapsed seed)

def gate (d l : Nat) (xs : Bits) : Gate where
  work := ForwardLoom.Escort.adjust (bias d (central l)) (ForwardLoom.Offset.word xs)
  limit := 2*width l
  ref := basis d (central l)
  address := Select.address (d+1) (central l)
  age := age d (central l)

def plan (d l : Nat) (xs : Bits) : Station where
  toGate := gate d l xs
  reserve := Duel.budget (Offset.size (d+1) l)
  fits := by
    change (seed program).P*age d (central l)≤_
    rw [ageEq,Duel.budget,←Offset.representative,←Select.length _ _ true]
    exact Couple.bounded target (Select.raw (d+1) (central l) true) (ready d (central l))
      (deadline (Select.raw (d+1) (central l) true).length+3)
      (by rw [Select.length];unfold deadline extra;have := (bounds d (central l)).2.2;omega)

def code := Station.code (fun w => plan (depth w.length-1) (amount w.length) (direct w))
  (↑(Rotor.Front.Pair.Compass.Queue.Fast.raw program).length+2)

variable (d m n : Nat) (b : Bool)

def station := plan d (m+n) (pair m n)
def entry := launch 0 (raw (d+1) m n b)
def start := (station d m n).start (entry d m n b)
def edit := (station d m n).edited (entry d m n b)
def clock := (station d m n).clock (entry d m n b) (Focus.power
  (Rotor.Front.Pair.Compass.Queue.Fast.raw program))

private theorem room (q : Rotor.Front.Pair.Compass.Queue.Fast.Clock) (r : Int)
    (h : Focus.origin q r) (e : Nat) : Focus.origin (Focus.age q e) r :=
  ⟨h.1,fun i hi => Focus.blank q r h (q.P*e) i hi⟩

theorem encoded : code.row (raw (d+1) m n b)=start d m n b := by
  rw [code,Station.encoded]
  · rw [selected,length,(recovery ..).1,(recovery ..).2];rfl
  rw [selected,length,(recovery ..).1,(recovery ..).2]
  exact room _ _ (Focus.room (Rotor.Front.Pair.Compass.Queue.Fast.raw program))
    (shift d (central (m+n)))

theorem loaded : (clock d m n b).Loaded program :=
  (Station.table _ _ _ _).trans (Focus.agedLoaded _ _ (Focus.literal _))

theorem moving (i : Nat) (h : Focus.Path.live program (raw (d+1) m n b) (i+1)) :
    let c := clock d m n b
    let u := elapsed program (raw (d+1) m n b) i
    let s := state program (raw (d+1) m n b) i
    c.State s u ∧ c.parse (c.row u) (3*i) s.tape=true ∧
      ∃ t,0<t ∧ (∀ k,c.RawMove (shape program) (c.row u) k ↔ k=t) ∧
        u+t=elapsed program (raw (d+1) m n b) (i+1) ∧ c.State (CTS.next s) (u+t) :=
  Focus.Path.move (loaded d m n b) rfl h

theorem actual :
    let c := clock d m n b
    let t := (station d m n).ticks
    let r := (station d m n).point
    let a := Select.address (d+1) (central (m+n))
    c.x=start d m n b ∧ c.tap (a+1)+↑t=r ∧
    run c.x t r=c.row (age d (central (m+n))) (c.tap (a+1)) ∧
    (∀u≤t+Duel.budget (Offset.size (d+1) (m+n)),¬detector.fires (run c.x u)) :=
  Station.actual (station d m n) (entry d m n b)
    (Focus.power (Rotor.Front.Pair.Compass.Queue.Fast.raw program))

theorem single (i : Int) :
    edit d m n b i≠run (start d m n b) (station d m n).ticks i ↔ i=(station d m n).point :=
  Station.changed ..

end Rule30.SparseTag.Posting
