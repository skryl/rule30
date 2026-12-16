import Rule30.MovingReelHingeSource

/-!
Use the same one-bank word for the input and the result. Both
runs pass through the same even-frame filter. If X had odd length,
the filter starts Y in the opposite phase. On that branch a live
Y run must be even, so this changes no counts.
-/
namespace Rule30.MovingReel.Hinge
open Spool (Frames select archive finish bits)
open Needle (Glyph word slot alphabet budget)
open DoubleRelay.Bobbin.Track.Twin (firstPower)

variable {Q : Type} {m : Nat}

def route (r : Q) (w : List (Glyph Q)) := w.flatMap (slot 1 1 r r)

def front (w : List (Glyph Q)) : Ballot.Code :=
  let u := w.dropLast
  let xs := u.tail.filter (fun g=>match g with | .x=>true | _=>false)
  let ys := u.dropLast.filter (fun g=>match g with | .y=>true | _=>false)
  (xs.map (fun _=>some true)++[none])++(ys.map (fun _=>some true)++[some false])

theorem base (s : Two.Config Q) : front (word s)=both (extra s.x) (extra s.y) := by
  simp [front,word,List.tail_append_of_ne_nil (Clasp.present s.x .x),
    List.dropLast_append_of_ne_nil (Clasp.present s.y .y),both,left,right,extra,high]

theorem countY (x y : Nat) (h : ¬(x=0 ∧ y=0)) :
    (2^y+(if decide (x=0) then 0 else 1))/2=2^(y-1) := by
  by_cases e : x=0
  · cases y with
    | zero => exact (h ⟨e,rfl⟩).elim
    | succ y => simp [e,Nat.pow_succ]
  simp [e,firstPower]

theorem filter (r : Q) (s : Two.Config Q) (a : ¬(s.x=0 ∧ s.y=0)) :
    select false (route r (word s))=word (succState r s) := by
  rw [route,Needle.blocks,Nat.one_mul,Nat.one_mul,Needle.half,
    Needle.repeatSelect,countY _ _ a,Needle.jump]
  simp [word,succState]

theorem cost (s : Two.Config Q) (r : Q) :
    (finish (archive (word s)++route r (word s))).length=3*(word s).length+5 := by
  rw [finish,List.length_append,List.length_map,List.length_append,Spool.arity,route,
    Needle.blocks,List.length_append,List.length_replicate,List.length_append,
    List.length_replicate,Needle.length]
  simp;omega

variable (r : Fin m)

def frames (w : List (Glyph (Fin m))) := finish (archive w++route r w)
def body (w : List (Glyph (Fin m))) :=
  (bits (Spool.alphabet (alphabet m)) (frames r w)).map some
def tape (w : List (Glyph (Fin m))) := front w++body r w
def row (w : List (Glyph (Fin m))) := Ballot.seed (tape r w)
def atData (w : List (Glyph (Fin m))) := run (row r w) (143*(w.length-1))

theorem exterior (w : List (Glyph (Fin m))) (j : Int)
    (l : j<Ballot.start (tape r w) ∨ -40<j) :
    row r w j=Rotor.Front.Pair.Compass.Queue.Flare.bit (246+j) := Ballot.exterior _ _ l

theorem launch (s : Two.Config (Fin m)) :
    row r (word s)=build (extra s.x) (extra s.y) (body r (word s)) := by
  rw [row,tape,base]
  rfl

theorem transmit (s : Two.Config (Fin m)) (a : ¬(s.x=0 ∧ s.y=0)) :
    Clasp.holds (Spool.alphabet (alphabet m)) (atData r (word s)) (frames r (word s)) := by
  have e : 0<extra s.x+extra s.y := by
    have := absent s.x
    have := absent s.y
    omega
  rw [atData,launch,show (word s).length-1=extra s.x+extra s.y+2 by
      rw [Needle.length];have := count s.x;have := count s.y;omega]
  exact delivered _ _ _ e

end Rule30.MovingReel.Hinge
