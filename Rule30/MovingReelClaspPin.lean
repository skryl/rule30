import Rule30.MovingReelClaspGate

/-!
The same station that decides the alarm receives the data after
a successful return. At date 132 in every later slot, site 3 gives
the data bit and every slot begins with the marker high.
-/
namespace Rule30.MovingReel.Clasp
open DoubleRelay.Bobbin.Track (Alphabet)
open Ballot (Marked seed)
open Spool (Frames bits width value)
open HiddenTile.Ivy.Fifo (Word)

variable {α : Type} (a : Alphabet α) {z : Row} {w : Frames α} {i j n : Nat}

def check (z : Row) (i : Nat) (x : α) :=
  (List.range (width a)).all (fun j=>pin z (width a*i+j) == value a (some x) j)

def read (z : Row) (i : Nat) := a.all.find? (check a z i)

def holds (z : Row) (w : Frames α) := Marked z (seed ((bits a w).map some))

theorem visits (f : holds a z w) (e : (bits a w)[i]?=some b) :
    (run z (143*i)) 9=true ∧ Ballot.Pins (run z (143*i)) (some b) ∧
    (run z (143*(i+1))) 9=true := by
  let u := bits a w
  have l : i<u.length := by
    apply Nat.lt_of_not_ge
    intro h
    rw [List.getElem?_eq_none h] at e
    contradiction
  have g : u=u.take i++b::u.drop (i+1) := by
    have d := List.take_append_drop i u
    rw [List.drop_eq_getElem_cons l,Option.some.inj
      ((List.getElem?_eq_getElem l).symm.trans e)] at d
    exact d.symm
  change Marked z (seed (u.map some)) at f
  rw [g,List.map_append,List.map_cons] at f
  have v := f.visit
  rw [List.length_map,List.length_take,Nat.min_eq_left (Nat.le_of_lt l)] at v
  rw [Nat.mul_succ,run_add]
  exact ⟨v.marker,v.read,v.next.1.marker⟩

theorem station (f : holds a z w) (i : Nat) (l : j<width a) :
    pin z (width a*i+j)=value a w[i]?.join j := by
  rw [Bool.eq_iff_iff,data (bits a w) f,Spool.atBit a w i l]

theorem same (f : holds a z w) (i : Nat) (x : α) :
    check a z i x=Spool.check a (Spool.row a w) i x := by
  rw [check,Spool.check,Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
  constructor
  all_goals
    intro h j l
    have q := List.mem_range.mp l
    simpa only [station a f i q,Spool.station a w i q 0 (by decide)] using h j l

theorem letter (f : holds a z w) (i : Nat) : read a z i=w[i]?.join := by
  have d : check a z i=Spool.check a (Spool.row a w) i := funext (same a f i)
  rw [read,d,←Spool.read,Spool.readRow]

def output (z : Row) (n : Nat) :=
  Spool.gather (read (Spool.alphabet a) z) false 0 n

theorem decode (f : holds (Spool.alphabet a) z (Spool.finish (Spool.archive v++w)))
    (l : (Spool.finish (Spool.archive v++w)).length≤n) :
    output a z n=(Spool.select false w).map some++[none] := by
  rw [output,Spool.gathers _ (fun j=>by rw [Nat.zero_add,letter _ f]) l,Spool.terminal,
    Spool.archived]

end Rule30.MovingReel.Clasp
