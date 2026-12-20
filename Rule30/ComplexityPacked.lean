import Rule30.ComplexityNCOne

/-!
Four operations on equal-length words. False acts by the identity and
true by a fixed five-cycle. Every level has exactly thirteen subwords.
-/
namespace Rule30.Complexity.Packed
open Actions (Cell)
open Balanced
open Balanced.Op
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000
set_option Elab.async false

def effect (b : Bool) (i : Cell) := if b then exec (word .a) i else i
def Holds (w : List Op) (b : Bool) := ∀i, exec w i=effect b i

inductive Port where
  | low | high | fixed (k : Op)
  deriving DecidableEq, Repr

inductive Logic where
  | meet | join | nand | nor
  deriving DecidableEq, Repr

def Logic.bit : Logic → Bool → Bool → Bool
  | meet, a, b => a && b
  | join, a, b => a || b
  | nand, a, b => !(a && b)
  | nor, a, b => !(a || b)

open Port
def Logic.code : Logic → List Port
  | meet => [fixed A,low,fixed A,fixed C,high,fixed B,fixed C,low,fixed B,high,fixed A,
      fixed idle,fixed idle]
  | join => [fixed A,low,fixed A,high,fixed B,fixed A,low,fixed A,fixed A,high,
      fixed A,fixed A,fixed B]
  | nand => [fixed B,low,fixed A,fixed C,high,fixed B,fixed C,low,fixed B,high,
      fixed A,fixed C,fixed idle]
  | nor => [fixed B,low,fixed A,high,fixed A,fixed B,fixed C,low,fixed A,fixed B,high,
      fixed B,fixed A]

theorem thirteen (c : Logic) : c.code.length = 13 := by cases c <;> rfl

def compute (a b : Bool) : List Port → Cell → Cell
  | [], i => i
  | low::l, i => compute a b l (effect a i)
  | high::l, i => compute a b l (effect b i)
  | fixed k::l, i => compute a b l (act k i)

theorem table (c : Logic) (a b : Bool) (i : Cell) :
    compute a b c.code i=effect (c.bit a b) i := by
  cases c <;> cases a <;> cases b <;> decide +revert +kernel

theorem idleRun (n : Nat) (i : Cell) : exec (List.replicate n idle) i=i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,exec,act,ih]

def field (n : Nat) (u v : List Op) : Port → List Op
  | low => u
  | high => v
  | fixed k => k::List.replicate n idle

def combine (c : Logic) (u v : List Op) :=
  c.code.flatMap (field (u.length-1) u v)

theorem expand {u v : List Op} {a b : Bool} (hu : Holds u a) (hv : Holds v b)
    (n : Nat) (l : List Port) (i : Cell) :
    exec (l.flatMap (field n u v)) i=compute a b l i := by
  induction l generalizing i with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, Balanced.append, ih]
    cases x with
    | low => rw [field,hu,compute]
    | high => rw [field,hv,compute]
    | fixed k => rw [field,exec,idleRun,compute]

theorem Holds.combine {u v : List Op} {a b : Bool} (hu : Holds u a) (hv : Holds v b)
    (c : Logic) : Holds (Packed.combine c u v) (c.bit a b) :=
  fun i => (expand hu hv _ c.code i).trans (table c a b i)

theorem length {u v : List Op} (e : u.length=v.length) (h : 0<u.length) (c : Logic) :
    (combine c u v).length = 13*u.length := by
  have r (l : List Port) :
      (l.flatMap (field (u.length-1) u v)).length=l.length*u.length := by
    induction l with
    | nil => simp
    | cons k l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul]
      cases k <;> simp [field] <;> omega
  rw [combine,r,thirteen]

def lit (b : Bool) : List Op := if b then [A,C,B] else [idle,idle,idle]

theorem literal (b : Bool) : Holds (lit b) b := by
  intro i
  cases b <;> rfl

def ops (w : List Op) : Script Unit := (w ++ word .ai).map (fun op => (.fixed,op))

def clock (w : List Op) := 14724*(w.length+4)+2

def row (w : List Op) : Row :=
  HiddenTile.Fir.view (frame (ops w) (fun _=>false))
    (↑(clock w) - ↑(11+20440*(w.length+4):Nat))

theorem raw (w : List Op) :
    Rule30.run (row w) (clock w) 0=decide (exec (w ++ word .ai) 2=2) := by
  let a : Unit → Bool := fun _ => false
  have t := Actions.physical (issue a (ops w))
  obtain ⟨wh,p,r⟩ := cost a (ops w) 2
  have l : (ops w).length=w.length+4 := by rw [ops,List.length_map,List.length_append];rfl
  have f : (ops w).map (select a)=w ++ word .ai := by
    rw [ops,List.map_map]
    exact List.map_id _
  rw [p,wh,r,eval,f,l,show 12*(1227*(w.length+4))+2=clock w by unfold clock;omega] at t
  rw [row,HiddenTile.Fir.view_run,HiddenTile.Fir.view,Int.add_zero]
  exact t

theorem Holds.physical {w : List Op} {b : Bool} (h : Holds w b) :
    Rule30.run (row w) (clock w) 0=b := by
  rw [raw,Balanced.append,h]
  cases b <;> decide +kernel

end Rule30.Complexity.Packed
