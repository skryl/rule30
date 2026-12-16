import Rule30.CopperLoomResult

/-! A single X/Y input stream with one trailing zero. Five additional X records identify the operand boundary and leave the generated FIFO unchanged. -/
namespace Rule30.Copper.Loom
open Rotor.Front.Pair.Compass hiding bit base clock
open Queue.Flare
open Queue.Flare.Drift.Meet (station)
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (base trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit deadline)
open Packet (Has evolve)
open ForwardLoom.Bobbin.Fifo
open Center.Reverse (word)
set_option Elab.async false

open HiddenTile.Ivy.Fifo (Word)

/-- A fixed five-X spacer is invisible after the first two generations. -/
def gap : Word := [false,false,false,false,false]
def joined (i j : Nat) := Depth.bitPrefix i++(gap++Depth.bitSuffix j)

theorem erase (q : Digit) (u : Word) : count q (gap++u)=count q u := by
  change count (q+1+1+1+1+1) u=_
  rw [show q+1+1+1+1+1=q by decide +revert]

theorem neutral (a b : Word) :
    turns (scan 0 (load (a++(gap++b)))) 2=turns (scan 0 (load (a++b))) 2 := by
  rw [transduction,transduction,count.append,erase,←count.append]

theorem separated (i j : Nat) : Depth.stops (load (joined i j)) ↔ i=j := by
  rw [←Depth.eqBits,joined,Depth.stops,Depth.stops,halt,halt,Depth.drop _ 2,neutral,
    ←Depth.drop _ 2]

/-- Left-to-right lexical parsing only. Each six-record digit has a Y
at slot one or three. The delimiter has neither. -/
def measure : Word → Nat × Nat
  | _::b::_::d::_::_::v =>
    if b || d then ((measure v).1+1,(measure v).2) else (0,(v.length+1-4)/6)
  | _ => (0,0)

theorem tagLength (a : Word) : (Depth.tags a).length=6*a.length := by
  induction a with
  | nil => rfl
  | cons b a ih =>
    rw [show Depth.tags (b::a)=Depth.record b++Depth.tags a from rfl,List.length_append,
      show (Depth.record b).length=6 by cases b <;> rfl,ih,List.length_cons]
    omega

theorem parse (a b : Word) :
    measure (Depth.tags a++(gap++(Depth.tags b++Depth.tail)))=(a.length,b.length) := by
  induction a with
  | nil =>
    have l : (Depth.tags b++Depth.tail).length=6*b.length+4 := by
      rw [List.length_append,tagLength];rfl
    obtain ⟨x,v,h⟩ : ∃x v,Depth.tags b++Depth.tail=x::v := by
      cases g : Depth.tags b++Depth.tail with
      | nil => rw [g] at l; simp at l
      | cons x v => exact ⟨_,_,rfl⟩
    rw [h]
    rw [h,List.length_cons] at l
    change (0,(v.length+1-4)/6)=(([] : Word).length,b.length)
    rw [show (v.length+1-4)/6=b.length by omega];rfl
  | cons c a ih =>
    rw [show Depth.tags (c::a)=Depth.record c++Depth.tags a from rfl,
       List.append_assoc,List.length_cons]
    cases c <;> change ((measure (Depth.tags a++(gap++(Depth.tags b++Depth.tail)))).1+1,
      (measure (Depth.tags a++(gap++(Depth.tags b++Depth.tail)))).2)=_ <;> rw [ih]

theorem parsed (i j : Nat) :
    measure (joined i j)=((Depth.tree (2*i)).length,(Depth.tree (2*j)).length) :=
  parse _ _

end Rule30.Copper.Loom
