import Rule30.PentaTwinBoth

/-! A live cell normally produces at most three cells. A special
packet holds the last two letters of a three-letter image. Two
packets per input, then two cells per packet, suffice in every case. -/
namespace Rule30.Penta.Twin
set_option Elab.async false
open Counter.Letter
open Cell
abbrev Lane := List (Option Cell)

def erase (w : Lane) := w.filterMap id

theorem erase.append (u v : Lane) : erase (u++v) = erase u ++ erase v :=
  List.filterMap_append

inductive Packet where
  | one (c : Option Cell)
  | pair (r v : Bool)
  deriving DecidableEq, Repr

open Packet
def put : List Cell → List Packet
  | [] => [one none,one none]
  | [a] => [one (some a),one none]
  | [a,b] => [one (some a),one (some b)]
  | a::(.val r d)::_::_ => [one (some a),pair r (d==V)]
  | _ => [one none,one none]

def get (b : Bool) : Packet → Lane
  | one c => [c,none]
  | pair r v => [some (.val r (if v then V else U)),some (.val r (if b then L else R))]

def unpack (b : Bool) (u : List Packet) : Lane := u.flatMap (get b)

theorem put_length (w : List Cell) : (put w).length=2 := by
  unfold put
  split <;> rfl

theorem get_length (b : Bool) (u : Packet) : (get b u).length=2 := by
  cases u <;> rfl

theorem unpack_length (b : Bool) (u : List Packet) : (unpack b u).length = 2*u.length := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [unpack,List.flatMap_cons,List.length_append,get_length,←unpack,ih,
      List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem unpack.append (b : Bool) (u v : List Packet) :
    unpack b (u++v) = unpack b u ++ unpack b v := List.flatMap_append

theorem packed (q b : Bool) (k : Action) (a : Cell) :
    let w := (effect b k a).output q
    erase (unpack b (put w)) = w := by
  cases k <;> cases a with
  | val r d => cases d <;> cases b <;> cases q <;> rfl
  | edge r => cases b <;> cases q <;> rfl

end Rule30.Penta.Twin
