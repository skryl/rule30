import Rule30.MovingReelRecastSize

/-!
At a marked station the entire pending word, including its end,
is observable by actual contacts. A shared lower field determines
that word uniquely, even with arbitrary continuations.
-/
namespace Rule30.MovingReel.Recast
open HiddenTile.Ivy.Fifo (Word)
open Ballot (Code seed Marked Pins)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade (Low)
open Rotor.Front.Pair.Compass.Queue.Flare (lit)

def Stores (z : Row) (v : Word) (u : Code) := Marked z (seed (record v++u))
def output (z : Row) (i : Nat) := run z (143*i+132)
def valid (z : Row) (i : Nat) := output z i 5
def data (z : Row) (i : Nat) := output z i 3

variable {v w : Word} {u t : Code} {x z : Row} {b : Bool} {i : Nat}

theorem Stores.pop (f : Stores z (b::v) u) :
    z 9=true ∧ Pins z (some b) ∧ Stores (run z 143) v u := by
  have g : Marked z (seed (some b::(record v++u))) := f
  exact ⟨g.marker,Marked.read (b:=some b) g,g.next.1⟩

theorem Stores.skip (f : Stores z (w++v) u) :
    Stores (run z (143*w.length)) v u := by
  rw [Stores,record,List.map_append,List.append_assoc,List.append_assoc] at f
  have g := f.visit
  rw [List.length_map] at g
  rw [Stores,record,List.append_assoc]
  exact g

theorem Stores.rest (f : Stores z v u) (l : i≤v.length) :
    Stores (run z (143*i)) (v.drop i) u := by
  have q : Stores z (v.take i++v.drop i) u := by rw [List.take_append_drop];exact f
  have g := q.skip
  rw [List.length_take,Nat.min_eq_left l] at g
  exact g

theorem Stores.read (f : Stores z v u) (q : v[i]?=some b) :
    valid z i=true ∧ data z i=b ∧ Stores (run z (143*(i+1))) (v.drop (i+1)) u := by
  have l : i<v.length := by
    apply Nat.lt_of_not_ge;intro a
    rw [List.getElem?_eq_none a] at q;contradiction
  have m := f.rest (Nat.le_of_lt l)
  rw [List.getElem?_eq_getElem l] at q
  rw [List.drop_eq_getElem_cons l,Option.some.inj q] at m
  rw [valid,data,output,run_add,Nat.mul_succ,run_add z (143*i) 143]
  exact ⟨m.pop.2.1.1,m.pop.2.1.2,m.pop.2.2⟩

theorem Stores.endOf (f : Stores z v u) :
    valid z v.length=false ∧ Marked (run z (143*(v.length+1))) (seed u) := by
  have g := f.rest (Nat.le_refl _)
  rw [List.drop_length] at g
  have m : Marked (run z (143*v.length)) (seed (none::u)) := g
  rw [valid,output,run_add,Nat.mul_succ,run_add z (143*v.length) 143]
  exact ⟨(Marked.read (b:=none) m).1,m.next.1⟩

theorem Stores.quiet (f : Stores z v u) (k : Nat) : ¬lit (run z k) :=
  Marked.quiet f k

theorem Stores.unique (f : Stores z v u) (g : Stores z w t) : v=w := by
  induction v generalizing z w with
  | nil =>
    cases w with
    | nil => rfl
    | cons b w =>
      have q : valid z 0=false := f.endOf.1
      rw [(g.read (i:=0) (b:=b) rfl).1] at q;contradiction
  | cons b v ih =>
    have q := f.read (i:=0) (b:=b) rfl
    cases w with
    | nil =>
      have e : valid z 0=false := g.endOf.1
      rw [q.1] at e;contradiction
    | cons c w =>
      have e := g.read (i:=0) (b:=c) rfl
      rw [←q.2.1,←e.2.1,ih f.pop.2.2 g.pop.2.2]

theorem Stores.uniqueWest (f : Stores z v u) (g : Stores x w t) (e : Low z x) : v=w :=
  f.unique (t:=t) ⟨fun j l=>(e j l).trans (g.1 j l),f.2⟩

end Rule30.MovingReel.Recast
