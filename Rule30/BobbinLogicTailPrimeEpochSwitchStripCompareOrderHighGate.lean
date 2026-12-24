import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderHighGrow

/-! A five-input gate loads the new high bit. For the control
pattern 1110, site 113 supplies the result at relative depth 111.
All sites farther east are arbitrary throughout the statement. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.High
open Plan.Packed (pack_bit)
open Carrier (ray)

def gate (a b c d e : Bool) :=
  if b=c then
    if b then !a || d || e else a || !d
  else !a

def answer (x : Row) := gate (x 109) (x 110) (x 111) (x 112) (x 113)

def entry (u : Bool) : Fin 8 := if u then 4 else 0

def read (v : Nat) :=
  gate (v.testBit 0) (v.testBit 1) (v.testBit 2) (v.testBit 3) (v.testBit 4)

private theorem calculate (v : Fin (2^6)) :
    showsBlock (run (extra field 6 v.val) 4) (shape (entry (read v.val)))=true := by
  decide +revert +kernel

private theorem bit (x : Row) (i : Nat) (l : i<6) :
    (bits x field 6).val.testBit i=x (109+↑i) := by
  rw [bits,pack_bit,decide_eq_true l,Bool.true_and,show ↑(field.width+i:Nat)+1=(109:Int)+↑i
    by have a : field.width=108 := rfl;omega]

theorem fromRow (x : Row) : read (bits x field 6).val=answer x := by
  rw [read,bit _ 0 (by decide),bit _ 1 (by decide),bit _ 2 (by decide),bit _ 3 (by decide),
    bit _ 4 (by decide)]
  rfl

theorem evaluate {x : Row} {q : Bool} (h : valid x [] q) (g : Exact x field) :
    Exact (Wake.view x 4) (shape (entry (answer x))) := by
  rw [←fromRow]
  exact shrink (many h (longer g 6) 4) (calculate _)

theorem direct (e : Bool) : gate true true true false e=e := by cases e <;> rfl

theorem active {x : Row} {q : Bool} (h : valid x [] q) (g : Exact x field) (m : Nat) :
    let y := Wake.view x 4
    sample (ray y (5*m)) (2*↑m)=digits (count (entry (answer x)) m) ∧
    acts y (5*m) (2*↑m) :=
  repeated (endless h 4) (evaluate h g) m

private theorem transfer (v : Fin (2^6)) (a : v.val.testBit 0=true)
    (b : v.val.testBit 1=true) (c : v.val.testBit 2=true) (d : v.val.testBit 3=false) :
    let u := cycle (extra field 6 v.val)
    110<u.width ∧ u.word.testBit 110=(!v.val.testBit 4) := by
  decide +revert +kernel

theorem returned {x : Row} {q : Bool} (h : valid x [] q) (g : Exact x field)
    (a : x 109=true) (b : x 110=true) (c : x 111=true) (d : x 112=false) :
    Wake.view x 1 111=(!x 113) ∧ Wake.view x 4 111=x 113 ∧
      Exact (Wake.view x 4) (shape (entry (x 113))) := by
  have u := transfer (bits x field 6) ((bit x 0 (by decide)).trans a)
    ((bit x 1 (by decide)).trans b) ((bit x 2 (by decide)).trans c)
    ((bit x 3 (by decide)).trans d)
  have v := (one h (longer g 6) 110 u.1).trans u.2
  rw [bit _ 4 (by decide)] at v
  have z := evaluate h g
  rw [answer,a,b,c,d,direct] at z
  have f := congrArg (fun p : Triple => p.2.2) (visible z)
  change Wake.view x 4 111=(digits (entry (x 113))).2.2 at f
  rw [show (digits (entry (x 113))).2.2=x 113 by cases x 113 <;> rfl] at f
  exact ⟨v,f,z⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.High
