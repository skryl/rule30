import Rule30.Register
import Rule30.TransitWestLatch

/-!
A gate library with a blank workspace between instructions. The raw
accumulator occupies site 15. Two operand pulses set precisely one of
sites 1 and 3. Fourteen program pulses execute any of the 16 two-input
truth tables and reset every workspace bit. A separate seven-pulse
exit restores the carrier without losing the accumulator.
-/
namespace Rule30.Transit.West.Gates
open Carrier (Agree ray)
open Commands (Op program)
open Register (inject pulses eval)

def Loaded (x : Row) (r : Nat) : Prop := ∀ i : Nat, i < 15 → x (i+1)=r.testBit i

def tick (r : Nat) (q : Op) :=
  let z := inject r q
  (z ^^^ ((z >>> 1) ||| (z >>> 2))) &&& 32767

def applyOps (r : Nat) (qs : List Op) := qs.foldl tick r

structure Ready (x : Row) (qs : List Op) (t r : Nat) : Prop where
  left : Agree 0 x (program qs t)
  data : Loaded x r

variable {x : Row} {r t : Nat} {q : Op} {qs rs : List Op} {a b : Bool}

private theorem pad (h : Loaded x r) (e : Commands.pair x 0=q) (i : Nat) (hi : i<17) :
    (inject r q).testBit i=x (i-1 : Int) := by
  have small : q.1.toNat+2*q.2.toNat<2^2 := by
    cases q with | mk u v => cases u <;> cases v <;> decide
  rw [inject,Nat.testBit_or,Nat.testBit_shiftLeft]
  match i with
  | 0 =>
    simp
    rw [← e]
    simp [Commands.pair,Nat.testBit_zero,Bool.toNat]
    cases x (-1) <;> decide
  | 1 =>
    simp
    rw [← e]
    simp [Commands.pair]
    cases l : x (-1) <;> cases v : x 0 <;> decide
  | j+2 =>
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small
      (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [show (j:Int)+2-1=j+1 by omega,h j (by omega)]

theorem Loaded.next (h : Loaded x r) (e : Commands.pair x 0=q) : Loaded (ray x 1) (tick r q) := by
  intro i hi
  have mask : (32767:Nat).testBit i=true := by
    rw [show 32767=2^15-1 by decide,Nat.testBit_two_pow_sub_one]
    simp [hi]
  simp only [tick,Nat.testBit_and,mask,Bool.and_true,Nat.testBit_xor,Nat.testBit_or,
    Nat.testBit_shiftRight]
  rw [pad h e _ (by omega),pad h e _ (by omega),pad h e _ (by omega),Carrier.advance]
  simp only [ray,run,Int.ofNat_zero,Int.sub_zero,localRule]
  congr 2 <;> first | omega | (congr 1 <;> omega)

theorem Ready.next (h : Ready x (q::qs) t r) : Ready (ray x 1) qs (t+1) (tick r q) := by
  have l := h.left
  rw [program] at l
  refine ⟨fun j hj => (l.after _ _ hj).trans (Commands.advance_undo q _ _ hj),h.data.next ?_⟩
  rw [show Commands.pair x 0=Commands.pair (Commands.undo q (program qs (t+1))) 0 by
    unfold Commands.pair;rw [l _ (by decide),l _ (by decide)],Commands.prepared,Commands.back]

theorem Ready.run (h : Ready x (qs++rs) t r) :
    Ready (ray x qs.length) rs (t+qs.length) (applyOps r qs) := by
  induction qs generalizing x t r with
  | nil => rwa [List.length_nil,Nat.add_zero,show ray x 0=x by funext j; simp [ray,Rule30.run]]
  | cons q qs ih =>
    rw [List.cons_append] at h
    rw [List.length_cons,show qs.length+1=1+qs.length by omega,Carrier.add,
      show t+(1+qs.length)=t+1+qs.length by omega]
    exact ih h.next

def acc (b : Bool) : Nat := if b then 16384 else 0
def operands (a b : Bool) := (if a then 1 else 4)+acc b
def put (a : Bool) := pulses (if a then "01" else "13")

/-- The table uses exactly the same input numbering as Register.eval. -/
def gate (g : Fin 16) : List Op := pulses (match g.val with
  | 0 => "32132200131203"
  | 1 => "32122312210323"
  | 2 => "23311131201130"
  | 3 => "22211102011300"
  | 4 => "32132231103230"
  | 5 => "32122330232113"
  | 6 => "33323322210323"
  | 7 => "22201113320113"
  | 8 => "22210231210323"
  | 9 => "33323333201130"
  | 10 => "00231100232113"
  | 11 => "32123311020113"
  | 12 => "22211022103230"
  | 13 => "23300022120113"
  | 14 => "32122303201130"
  | _ => "32132213320113")

theorem put_table (a b : Bool) : (put a).length=2 ∧ applyOps (acc b) (put a)=operands a b := by
  decide +revert +kernel

theorem size (g : Fin 16) : (gate g).length=14 := by decide +revert +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
theorem table (g : Fin 16) (a b : Bool) :
    applyOps (operands a b) (gate g) = acc (eval g a b) := by
  decide +revert +kernel

theorem Loaded.value (h : Loaded x (acc b)) : x 15=b := by
  have e (v : Bool) : (acc v).testBit 14=v := by decide +revert
  exact (h 14 (by decide)).trans (e b)

theorem Loaded.blank (h : Loaded x (acc b)) (i : Int) (lo : 0<i) (hi : i<15) :
    x i=false := by
  have q := h (i-1).toNat (by omega)
  rw [show (↑(i-1).toNat:Int)+1=i by omega] at q
  have e (v : Bool) (j : Fin 14) : (acc v).testBit j.val=false := by decide +revert
  exact q.trans (e b ⟨(i-1).toNat,by omega⟩)

theorem Loaded.pair (h : Loaded x (operands a b)) : x 1=a ∧ x 3= !a ∧ x 15=b := by
  have e (u v : Bool) : (operands u v).testBit 0=u ∧ (operands u v).testBit 2= !u ∧
      (operands u v).testBit 14=v := by decide +revert
  exact ⟨(h 0 (by decide)).trans (e a b).1,(h 2 (by decide)).trans (e a b).2.1,
    (h 14 (by decide)).trans (e a b).2.2⟩

abbrev Instruction := Bool × Fin 16

def script (w : List Instruction) := w.flatMap fun i => put i.1 ++ gate i.2
def result (w : List Instruction) (b : Bool) := w.foldl (fun z i => eval i.2 i.1 z) b

theorem length (w : List Instruction) : (script w).length=16*w.length := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [script,List.flatMap_cons,List.length_append,List.length_append,
      (put_table _ false).1,size,← script,ih,List.length_cons]
    omega

theorem compute (w : List Instruction) (b : Bool) :
    applyOps (acc b) (script w) = acc (result w b) := by
  induction w generalizing b with
  | nil => rfl
  | cons i w ih =>
    have append (z : Nat) (u v : List Op) :
        applyOps z (u++v) = applyOps (applyOps z u) v := List.foldl_append
    rw [script,List.flatMap_cons,append,append,(put_table ..).2,table,← script,ih]
    rfl

/-- Exit with the known surrounding carrier in the requested phase. -/
def finish (phase : Fin 4) : List Op := pulses (match phase.val with
  | 0 => "1222011"
  | 1 => "1333232"
  | 2 => "0012220"
  | _ => "0122201")

theorem finish_size (s : Fin 4) : (finish s).length=7 := by decide +revert +kernel

theorem held (s : Fin 4) (b : Bool) :
    (applyOps (acc b) (finish s)).testBit 14=b := by decide +revert +kernel

theorem aligned (s : Fin 4) (b : Bool) (i : Fin 14) :
    (applyOps (acc b) (finish s)).testBit i.val=ray Carrier.background s.val (i.val+1) := by
  decide +revert +kernel

end Rule30.Transit.West.Gates
