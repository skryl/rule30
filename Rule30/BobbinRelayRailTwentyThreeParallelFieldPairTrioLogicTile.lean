import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicFormula

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Three physical building blocks suffice. A switch has two settings
whose eight-tick images differ in one unsigned cell. The short
certificates retain the entire unconsumed tape.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Logic

variable {α : Type}

inductive Tile where
  | a
  | b
  | pin (value : Bool)
  deriving Repr

def Tile.span : Tile → Nat
  | .a => 14
  | .b => 20
  | .pin _ => 34

def Tile.place : Tile → Tape → Tape
  | .a => prefixTape [false]
  | .b => prefixTape [true]
  | .pin b => Write.load (!b)

def assemble : List Tile → Tape → Tape
  | [],s => s
  | t::ts,s => t.place (assemble ts s)

def span : List Tile → Nat
  | [] => 0
  | t::ts => t.span+span ts

def suffix : Bool → List Tile
  | false => [.b,.a,.b,.a,.a,.a,.a]
  | true => [.pin false,.a,.a,.a,.b,.a]

def gate (neg value : Bool) : List Tile := .pin value::suffix neg
def close : List Tile := [.pin false,.a,.a,.pin false,.b,.a,.a,.a,.a,.a]

theorem sizeGate (neg value : Bool) : span (gate neg value)=144 := by cases neg <;> rfl
theorem sizeClose : span close=186 := rfl

structure Hop where
  extra : Nat
  mid : Trace
  out : Trace

def Hop.check (g : Hop) (u : Trace) : Tile → Bool
  | .a => verifies u g.out false g.extra
  | .b => verifies u g.out true g.extra
  | .pin false => review u g.mid g.out true 14 16 g.extra
  | .pin true => review u g.mid g.out false 18 12 g.extra

theorem Hop.ok {g : Hop} {tile : Tile} (e : g.check u tile=true) :
    Panel u g.out tile.place tile.span g.extra := by
  cases tile with
  | a => exact plain (a:=false) (Field.single e)
  | b => exact plain (a:=true) (Field.single e)
  | pin value =>
    cases value
    · exact double (d:=true) (t:=g.mid) (j:=14) (l:=16) (by decide) e
    · exact double (d:=false) (t:=g.mid) (j:=18) (l:=12) (by decide) e

def weight : List Hop → Nat
  | [] => 0
  | g::gs => g.extra+weight gs

def valid (v : Trace) : Trace → List Tile → List Hop → Bool
  | u,[],[] => u == v
  | u,t::ts,g::gs => g.check u t && valid v g.out ts gs
  | _,_,_ => false

theorem idle (u : Trace) : Panel u u id 0 0 := by
  refine ⟨fun _ _ => rfl,fun _ => ?_,?_,?_⟩
  · funext i;rw [drop,Nat.zero_add];rfl
  · intro x s n i h _
    exact h
  intro x s n hn h _
  exact ⟨rfl,h⟩

theorem verify {ts : List Tile} {gs : List Hop} (e : valid v u ts gs=true) :
    Panel u v (assemble ts) (span ts) (weight gs) := by
  induction ts generalizing u gs with
  | nil =>
    cases gs
    · rw [valid,beq_iff_eq] at e
      subst u
      exact idle v
    · contradiction
  | cons t ts ih =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      rw [valid,Bool.and_eq_true] at e
      exact (Hop.ok e.1).follow (ih e.2)

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
