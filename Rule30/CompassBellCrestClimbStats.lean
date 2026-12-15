import Rule30.CompassBellCrestClimbWalkPath

/-!
Additional finite statistics for the exceptional offset and
the comparison clock. Each raw one uses a fixed list of at most
three local letters. The table does not grow with the input.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb.Path
open Pulse (Word)

def stats : Phase → List Phase → Int × Nat
  | _,[] => (0,0)
  | q,t::ts =>
    let u := hits q (copies t)
    let z := stats (lane q (amount t)) ts
    (((u.map amount).sum)+z.1,(markers u).length+z.2)

def observed (w : Word) := stats (start w) (original w)

theorem measured (q : Phase) (qs : List Phase) :
    let u := hits q (writes qs)
    stats q qs=(((u.map amount).sum),(markers u).length) := by
  induction qs generalizing q with
  | nil => rfl
  | cons t ts ih =>
    dsimp only
    have app (u v : List Phase) :
        ((u++v).map amount).sum=(u.map amount).sum+(v.map amount).sum := by
      rw [←total,←total,←total,writes,List.flatMap_append,massAppend];rfl
    rw [stats,ih,show writes (t::ts)=copies t++writes ts from rfl,hitsAppend,
      phaseEnd,app]
    simp only [markers,List.filter_append,List.length_append]
    rfl

def position (w : Word) : Nat → Phase
  | 0 => phase false
  | d+1 => if (start w).val%7=0 ∨ d<2 then (clock w d).1
    else lane (clock w 1).1 (observed w).1

theorem positionAt (w : Word) (d : Nat) : position w d=(current w d).q := by
  rw [←phaseCorrect]
  cases d with
  | zero => rfl
  | succ d => rw [position,phaseAt,observed,measured];rfl

def initialLength (w : Word) := 1+(markers (original w)).length
def secondLength (w : Word) := 1+(observed w).2
def stride (w : Word) := if (start w).val%7=0 then secondLength w else 1

theorem firstLine (w : Word) : (series.line w 0).length=initialLength w :=
  directSize _

theorem secondLine (w : Word) : (series.line w 1).length=secondLength w := by
  have a : secondLength w=1+(markers (hits (start w) (line w))).length := by
    rw [secondLength,observed,measured];rfl
  change (route w 1).length=_
  rw [route,a]
  split
  · rename_i e
    have h := Climb.length (upper (start w)) (parse (line w))
    rw [parsed,←grid _ e,←starts,values,List.length_map] at h
    rw [size,h];rfl
  rw [if_pos rfl,directSize]

theorem more (w : Word) (d : Nat) : (series.line w (d+2)).length=stride w := by
  rw [stride,←secondLine]
  change (route w (d+2)).length=if _ then (route w 1).length else 1
  rw [route,route]
  split
  · rw [size,size]
  rw [if_neg (by omega)]
  rfl

theorem positive (w : Word) : 0<stride w := by
  rw [←more w 0]
  exact series.occupied _ _

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb.Path
