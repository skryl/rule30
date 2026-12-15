import Rule30.ForwardLoomGrid

/-! A whole-pass certificate transports both liveness and the
first exhaustion time. The clock correction measures the departure
from four commands per run element. -/
namespace Rule30.ForwardLoom.Grid.Runs
open Spark.Source (atStep Stops before add combine)

def live (x : Runs) := ∀d,¬CTS.halted (atStep x.row d)
def drains (x : Runs) (d : Int) :=
  0≤4*x.sum+d ∧ Stops x.row (4*x.sum+d).toNat

structure Chain (x y : Runs) (r : Int) : Prop where
  valid : x.ok → y.ok
  back : x.ok → y.live → x.live
  clock : x.ok → ∀d,y.drains d → x.drains (r+d)

variable {x y z : Runs} {a b : Int}

theorem Chain.thenStep (u : Chain x y a) (v : Chain y z b) : Chain x z (a+b) where
  valid h := v.valid (u.valid h)
  back h g := u.back h (v.back (u.valid h) g)
  clock h d e := by rw [Int.add_assoc];exact u.clock h _ (v.clock (u.valid h) d e)

theorem Chain.refl (x : Runs) : Chain x x 0 :=
  ⟨id,fun _ => id,fun _ d e => by rw [Int.zero_add];exact e⟩

theorem reaches (h : x.ok) {d : Nat} (l : x.row.tape.length≤d) :
    atStep x.row d=atStep x.down.row (d-x.row.tape.length) := by
  conv => lhs;rw [←Nat.add_sub_of_le l,add,x.one h]

def fee (x : Runs) := 4*x.down.sum-2*x.sum

theorem next (x : Runs) : Chain x x.down x.fee where
  valid := x.preserved
  back h g := by
    intro d
    by_cases l : d<x.row.tape.length
    · exact before _ l
    rw [reaches h (by omega)]
    exact g _
  clock h d e := by
    obtain ⟨f,g⟩ := e
    have w := x.width h
    unfold drains fee
    refine ⟨by omega,?_⟩
    rw [show (4*x.sum+(4*x.down.sum-2*x.sum+d)).toNat=
      x.row.tape.length+(4*x.down.sum+d).toNat by omega]
    exact combine (by rw [x.one h];exact g)

theorem stable (h : x.ok) (b : 0<x.sum) (e : x.down=x) : x.live := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases l : d<x.row.tape.length
    · exact before _ l
    rw [reaches h (by omega),e]
    have := x.width h
    exact ih _ (by omega)

def jump (x : Runs) : Nat → Runs
  | 0 => x
  | k+1 => x.down.jump k

def bill (x : Runs) : Nat → Int
  | 0 => 0
  | k+1 => x.fee+x.down.bill k

theorem journey (x : Runs) (k : Nat) : Chain x (x.jump k) (x.bill k) := by
  induction k generalizing x with
  | zero => exact Chain.refl _
  | succ k ih => exact (next x).thenStep (ih _)

theorem fixed (e : x.down=x) (d : Nat) : x.jump d=x := by
  induction d with
  | zero => rfl
  | succ d ih => rw [jump,e,ih]

theorem free (e : x.down=x) (r : x.fee=0) (d : Nat) : x.bill d=0 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [bill,e,ih,r,Int.zero_add]

end Rule30.ForwardLoom.Grid.Runs
