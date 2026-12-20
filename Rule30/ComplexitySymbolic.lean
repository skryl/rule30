import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicWire
import Rule30.Locality

/-!
A symbolic prediction instance is an explicit odd-length word over
constants and variable names. The clock is its radius. No formula,
branch choices or compiled constants are needed by the predictor.
-/
namespace Rule30.Complexity.Symbolic
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Trio
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
set_option Elab.async false
variable {α β : Type}

inductive Letter (α : Type) where
  | fixed (b : Bool)
  | name (key : α)
  deriving Repr, DecidableEq

abbrev Assignment (α : Type) := α → Bool

def Letter.read (a : Assignment α) : Letter α → Bool
  | fixed b => b
  | name j => a j

structure Instance (α : Type) where
  data : List (Letter α)
  odd : data.length%2=1

def Instance.ticks (q : Instance α) := q.data.length/2

theorem width (q : Instance α) : q.data.length=2*q.ticks+1 := by
  have h := q.odd
  unfold Instance.ticks
  omega

def Instance.row (q : Instance α) (a : Assignment α) : Row := fun z =>
  if z < -↑q.ticks then false else
    Letter.read a (q.data[(z+↑q.ticks).toNat]?.getD (.fixed false))

def Instance.predict (q : Instance α) (a : Assignment α) :=
  run (q.row a) q.ticks 0

def capture (t : Nat) (p : Int → Letter α) : Instance α where
  data := List.ofFn fun j : Fin (2*t+1) => p (↑j.val-↑t)
  odd := by rw [List.length_ofFn];omega

theorem size (t : Nat) (p : Int → Letter α) :
    (capture t p).data.length=2*t+1 := List.length_ofFn

theorem radius (t : Nat) (p : Int → Letter α) : (capture t p).ticks=t := by
  rw [Instance.ticks,size]
  omega

theorem projection (p : Int → Letter α) (t : Nat) (a : Assignment α) :
    (capture t p).predict a=run (fun z=>Letter.read a (p z)) t 0 := by
  rw [Instance.predict,radius]
  apply light_cone
  intro z l u
  rw [Instance.row,radius,if_neg (by omega),List.getElem?_eq_getElem (by rw [size];omega),
    Option.getD_some]
  simp only [capture,List.getElem_ofFn]
  congr 2
  omega

def sheet (outer : Bool) (f : Logic.Formula α) (z : Int) : Letter α :=
  match Logic.wiring outer f z with
  | none => .fixed (Logic.seed outer f (fun _=>false) z)
  | some key => .name key

def compile (outer : Bool) (f : Logic.Formula α) :=
  capture (Logic.time outer f) (sheet outer f)

theorem symbol (outer : Bool) (f : Logic.Formula α) (a : Assignment α) (z : Int) :
    Letter.read a (sheet outer f z)=Logic.seed outer f a z := by
  have e := Logic.wire outer f a (fun _=>false) z
  unfold sheet
  cases h : Logic.wiring outer f z <;> rw [h] at e <;> exact e.symm

theorem correct (outer : Bool) (f : Logic.Formula α) (a : Assignment α) :
    (compile outer f).predict a=Logic.eval outer f a := by
  have e : (fun z=>Letter.read a (sheet outer f z))=Logic.seed outer f a :=
    funext (symbol outer f a)
  rw [compile,projection,e,Logic.correct]

theorem costs (outer : Bool) (f : Logic.Formula α) :
    (compile outer f).ticks=33+96*f.flatten.length+120*f.length ∧
    (compile outer f).data.length=67+192*f.flatten.length+240*f.length ∧
    (compile outer f).data.length≤67+240*Logic.size f := by
  rw [compile,radius,size,Logic.time,Logic.size]
  omega

end Rule30.Complexity.Symbolic
