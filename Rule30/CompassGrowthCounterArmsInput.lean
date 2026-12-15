import Rule30.CompassGrowthCounterArmsSim

/-!
One finite binary presentation for the two words, two amounts and
initial selection. Only the rightmost site of the patch depends
on the selected word.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Arms
open Pulse (Word)
open Stop (detector)

variable {k : Nat} (p : Program k) (m : Money) (b : Bool)

def words := Pulse.pack (table 4 (Latch.cells (p false))) (table 4 (Latch.cells (p true)))

def decode (k : Nat) (w : Word) : Program k := fun v =>
  Latch.decode k (if v then (Pulse.parse w).2 else (Pulse.parse w).1)

theorem restored : decode k (words p)=p := by
  funext v
  cases v <;> simp [decode,words,Pulse.parsed,Latch.restored]

def input := b::indexWord k (words p) m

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

theorem correct (h : Valid p) :
    Halts (Two.step (machine p)) (Two.stopped (machine p)) (incoming m k b) ↔
      detector.eventually (code.row (input p m b)) := by
  rw [prepared]
  exact (simulation p h).correct (initial p h m b)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Arms
