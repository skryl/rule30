import Rule30.CompassGrowthCounterLineSim

/-!
One binary encoder for every cycle length, every instruction and
every assignment of exits. Each cell occupies four raw bits.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line
open Pulse (Word)
open Four.Signed (digits)

def table {k : Nat} (n : Nat) (f : Phase k → Nat → Bool) : Word :=
  List.ofFn fun i : Fin (n*(k+1)) => f (slot k (i.val/n)) (i.val%n)

theorem table_cell {k n : Nat} (f : Phase k → Nat → Bool) (q : Phase k) (i : Nat) (l : i<n) :
    Pulse.bit (table n f) (n*q.val+i)=f q i := by
  have g : n*q.val+i<n*(k+1) := by
    have h := Nat.mul_le_mul_left n q.isLt
    rw [Nat.succ_eq_add_one,Nat.mul_add,Nat.mul_one] at h
    omega
  have h : slot k q.val=q := Fin.ext (Nat.mod_eq_of_lt q.isLt)
  rw [table,Pulse.bit,List.getElem?_eq_getElem (by rw [List.length_ofFn];exact g),
    Option.getD_some,List.getElem_ofFn]
  rw [Nat.mul_add_div (by omega : 0<n),Nat.div_eq_of_lt l,Nat.add_zero,h,
    Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt l]

def indexWord (k : Nat) (w : Word) (m : Money) :=
  Pulse.pack (digits k) (Pulse.pack w (Growth.input m.x m.y))

def consult (f : Nat → Word → Money → List Pins × Bool) (w : Word) :=
  let u := Pulse.parse w
  let v := Pulse.parse u.2
  let r := Growth.operands v.2
  f (Watched.pack u.1) v.1 ⟨r.1,r.2⟩

theorem applied (f : Nat → Word → Money → List Pins × Bool)
    (k : Nat) (w : Word) (m : Money) :
    consult f (indexWord k w m)=f k w m := by
  simp [consult,indexWord,Pulse.parsed,Tally.digits_eq,Growth.input,Growth.operands]

def opBit (p : Op) : Nat → Bool
  | 0 => match p with
    | .incY | .decY => true
    | _ => false
  | _ => match p with
    | .decX | .decY => true
    | _ => false

def load (a b : Bool) : Op :=
  if b then if a then .decY else .decX else if a then .incY else .incX

theorem loaded_op (p : Op) : load (opBit p 0) (opBit p 1)=p := by cases p <;> rfl

namespace Latch
open Stop (detector)
variable {k : Nat} (p : Program k) (m : Money)

def cells (q : Phase k) : Nat → Bool
  | 0 => opBit (p q).op 0
  | 1 => opBit (p q).op 1
  | 2 => (p q).normal
  | _ => (p q).zero

def decode (k : Nat) (w : Word) : Program k := fun q =>
  let f := fun i => Pulse.bit w (4*q.val+i)
  ⟨load (f 0) (f 1),f 2,f 3⟩

theorem restored : decode k (table 4 (cells p))=p := by
  funext q
  rw [decode]
  dsimp only
  rw [table_cell _ _ _ (by decide),table_cell _ _ _ (by decide),
    table_cell _ _ _ (by decide),table_cell _ _ _ (by decide),cells,cells,cells,cells,loaded_op] <;> decide

def input := indexWord k (table 4 (cells p)) m

def job (k : Nat) (w : Word) (u : Money) :=
  (commands (stream (decode k w) u) 0 (limit k u),true)

def code := Line.encode (consult job)

theorem unpack : consult job (input p m)=(commands (stream p m) 0 (limit k m),true) := by
  rw [input,applied,job,restored]

theorem prepared : code.row (input p m)=row p m := by
  rw [code,encoded,unpack];rfl

theorem length_input :
    (code.data (input p m)).length=8+105*limit k m := by
  simp only [code,Line.encode,unpack,List.length_ofFn,length]

theorem correct :
    Halts (Two.step (machine p)) (Two.stopped (machine p)) (start k m) ↔
      detector.eventually (code.row (input p m)) := by
  rw [prepared]
  exact (simulation p).correct (initial p m)

end Latch
end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line
