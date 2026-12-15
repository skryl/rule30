import Rule30.CompassGrowthCounterSwitchSim

/-!
Every table has one finite binary presentation. The initial
program bit appears in the actual patch at exactly one site.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Switch
open Pulse (Word)
open Stop (detector)

variable {k : Nat} (p : Program k) (m : Money) (b : Bool)

def cells (q : Phase k) : Nat → Bool
  | 0 => decide ((p q).action=.testY)
  | 1 => decide ((p q).action=.putY)
  | 2 => (p q).low
  | 3 => (p q).high
  | _ => (p q).empty

def decode (k : Nat) (w : Word) : Program k := fun q =>
  let f := fun i => Pulse.bit w (5*q.val+i)
  let op := if f 0 then Action.testY else if f 1 then .putY else .testX
  ⟨op,f 2,f 3,f 4⟩

theorem restored : decode k (table 5 (cells p))=p := by
  funext q
  rw [decode]
  dsimp only
  rw [table_cell _ _ _ (by decide),table_cell _ _ _ (by decide),
    table_cell _ _ _ (by decide),table_cell _ _ _ (by decide),
    table_cell _ _ _ (by decide),cells,cells,cells,cells,cells] <;> try decide
  cases p q with
  | mk a l h z => cases a <;> rfl

def input := b::indexWord k (table 5 (cells p)) m

def job (v : Bool) (k : Nat) (w : Word) (u : Money) :=
  (commands (stream (decode k w) u) 0 (count k u),v)

def unpack : Word → List Pins × Bool
  | [] => ([],false)
  | v::w => consult (job v) w

def code := Line.encode unpack

theorem parse : unpack (input p m b)=(commands (stream p m) 0 (count k m),b) := by
  rw [input,unpack,applied,job,restored]

theorem prepared : code.row (input p m b)=row p m b := by
  rw [code,encoded,parse];rfl

theorem length_input :
    (code.data (input p m b)).length=8+105*count k m := by
  simp only [code,Line.encode,parse,List.length_ofFn,length]

theorem single (v : Bool) :
    code.row (input p m v)=
      Growth.replace (code.row (input p m b)) (site (count k m) 0) v := by
  rw [prepared,prepared,row,row,record,record,isolated _ b v,(geometry _).1,length,
    site,Int.natCast_zero,Int.sub_zero]

theorem correct :
    Halts (Two.step (machine p)) (Two.stopped (machine p)) (start m b k) ↔
      detector.eventually (code.row (input p m b)) := by
  rw [prepared]
  exact (simulation p).correct (initial p m b)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Switch
