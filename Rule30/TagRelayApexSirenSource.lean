import Rule30.TagRelayApexSiren
import Rule30.CompassSirenGrow

/-! A source invariant for the actual Siren compiler. The first ordinary
one writes 10. Its generated successor can be marked or the machine
can keep circulating 10 forever. On the marked branch we preserve
the head and the emitted words of every flag train. Its length stays
outside the physical register. -/
namespace Rule30.TagRelay.Apex.Siren
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Rotor.Front.Pair.Compass.Pulse (Word)

namespace Source
open Rotor.Front.Pair.Compass.Siren (Tape after cycle flag render encode write rear more First join add)
open Rotor.Front.Pair.Compass.Siren renaming packet → block, start → initial, train → copies

def machine : Plan.Target where
  prog := ⟨2,by decide,fun i => if i.val=0 then [true,false] else []⟩
  mark := ⟨1,by decide⟩
  width := 2
  expands := by decide
  fits := by decide

abbrev compiled := (Rotor.Front.Pair.Compass.Siren.target machine).prog
abbrev Config := CTS.Config compiled
def input (i : Nibble) : Word :=
  if i=Siren.start then [true] else if i=ordinary then [true,false]
  else if i=zero then [false] else []
def seeds : List Nibble := [Siren.start,ordinary,zero,empty]
def current (i : Nibble) (n : Nat) : Config := after (initial machine (input i)) (4*n)

def consumed (i : Nibble) : Word :=
  if i=empty then [] else if i=5 then flag else
    [decide (i=Siren.start ∨ i=ordinary ∨ i=sourceOne),false,false,false]

def emitted (i : Nibble) : Word :=
  if i=Siren.start ∨ i=ordinary then encode [true,false]
  else if i=sourceOne then flag else if i=5 then flag++flag else []

/-- Only the last constructor identifies states of different lengths.
The unbounded source train is always nonempty and entirely flags. -/
inductive Holds : Nibble → Config → Prop
  | seed : Holds Siren.start (block machine 0 [some true])
  | generated : Holds sourceOne (block machine 1 [some true,some false])
  | pending : Holds queued (block machine 2 [some false,none])
  | live : Holds ordinary (block machine 0 [some true,some false])
  | silent : Holds pause (block machine 1 [some false,some true,some false])
  | blank : Holds zero (block machine 0 [some false])
  | endAt (c : Config) (h : c.tape=[]) : Holds empty c
  | flags (j n : Nat) : Holds 5 (block machine j (none::copies n))

variable {i : Nibble} {c : Config}

theorem began (h : i∈seeds) : Holds i (current i 0) := by
  simp only [seeds,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact .seed
  · exact .live
  · exact .blank
  · exact .endAt _ rfl

theorem Holds.progress (h : Holds i c) : Holds (move i) (after c 4) := by
  cases h with
  | seed => exact .generated
  | generated => exact .pending
  | pending => exact .flags 3 0
  | live => exact .silent
  | silent => exact .live
  | blank => exact .endAt _ rfl
  | endAt c e =>
    cases c with
    | mk p w =>
      change w=[] at e
      subst w
      exact .endAt _ rfl
  | flags j n =>
    rw [cycle,write,show copies n++[none,none]=none::copies (n+1) by
      rw [←more,rear (n+1),rear n,List.append_assoc];rfl]
    exact .flags _ _

theorem Holds.label (h : Holds i c) : i∈labels := by
  cases h <;> decide

theorem Holds.front (h : Holds i c) : c.tape.take 4=consumed i := by
  cases h with
  | endAt _ e => rw [e];rfl
  | _ => rfl

theorem Holds.pop (h : Holds i c) :
    (after c 4).tape=c.tape.drop 4 ++ emitted i := by
  cases h with
  | endAt _ e =>
    cases c with
    | mk p w => change w=[] at e;subst w;rfl
  | flags j n =>
    rw [cycle,write]
    change render (copies n++[none,none])=render (copies n) ++ (flag++flag)
    rw [join];rfl
  | _ => rfl

theorem invariant (h : i∈seeds) (n : Nat) : Holds (position i n) (current i n) := by
  induction n with
  | zero => exact began h
  | succ n ih =>
    rw [Siren.next,current,Nat.mul_succ,add]
    exact ih.progress

theorem generated :
    (current Siren.start 1).tape=encode [true,false] ∧
    (after (initial machine (input Siren.start)) 5).tape=
      [false,false,false] ++ encode [false] ++ flag ∧
    (current Siren.start 2).tape=encode [false] ++ flag := by
  exact ⟨rfl,rfl,rfl⟩

theorem grows (n : Nat) :
    current Siren.start (3+n)=block machine (3+n) (none::copies n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 3+n.succ=3+n+1 by omega,current,Nat.mul_succ,add]
    change after (current Siren.start (3+n)) 4=_
    rw [ih,cycle,write,show copies n++[none,none]=none::copies (n+1) by
      rw [←more,rear (n+1),rear n,List.append_assoc];rfl]

theorem marked : First machine (CTS.initial machine.prog (input Siren.start)) 1 := by
  constructor
  · exact ⟨rfl,rfl⟩
  intro n l e
  have : n=0 := by omega
  subst n
  exact (show ¬machine.marked (CTS.initial machine.prog (input Siren.start)) from
    fun g => (by have a := congrArg Fin.val g.1;change (0:Nat)=1 at a;omega)) e

end Source
end Rule30.TagRelay.Apex.Siren
