import Rule30.DoubleTapeSocketCarry
import Rule30.DoubleTapeCascadeLoad

/-! A single load for either geometric decision and for every
geometric length. The high digits open starting at tick 5930.
The controller and all later openings use triangular inversion
before the marker is placed. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket.Transfer
open Ruler
open Direction (Timer prepared)
open Direction.Cascade (Digit aim Train)
set_option Elab.async false

def floorRay (k : Nat) : Int := 166-16*k

def pair (d : Digit) : Row := fun i =>
  if i=182 then d.val.testBit 1 else
  if i=183 then d.val.testBit 0 else prepared false true false i

def helpers : Row := fun i => (3210:Nat).testBit (i-166).toNat

def localBoard (d : Digit) := aim (pair d) helpers 182 5910 16

def template (d : Digit) (ds : List Digit) :=
  aim (localBoard d) (Direction.Cascade.compile (pair d) 166 ds) 166 5930 (16*ds.length)

def Installed (x : Row) (d : Digit) (ds : List Digit) :=
  ∀ i, floorRay ds.length≤i → i<201 → x i=template d ds i

variable {x y z : Row} {n : Nat} {d : Digit} {ds : List Digit}

theorem template.high (d : Digit) (ds : List Digit) (i : Int) (hi : 182≤i) :
    template d ds i=pair d i := by
  rw [template,aim.outside _ _ _ _ _ _ (by omega),localBoard,aim.outside _ _ _ _ _ _ (by omega)]

theorem template.top (d : Digit) (ds : List Digit) (i : Int) (hi : 184≤i) :
    template d ds i=prepared false true false i := by
  rw [template.high _ _ _ (by omega),pair,if_neg (by omega),if_neg (by omega)]

theorem Installed.digit (h : Installed x d ds) : value x=d.val := by
  have bits (d : Digit) :
      Direction.rawPair (d.val.testBit 0) (d.val.testBit 1)=d.val := by
    decide +revert +kernel
  rw [value,h 182 (by unfold floorRay;omega) (by decide),
    h 183 (by unfold floorRay;omega) (by decide),
    template.high _ _ _ (by decide),template.high _ _ _ (by decide)]
  exact bits d

theorem template.ready (d : Digit) (ds : List Digit) : Ready (template d ds) := by
  have up (j : Int) (hi : 166≤j) : template d ds j=localBoard d j :=
    aim.outside _ _ _ _ _ _ (.inr hi)
  intro i hi
  rw [Ruler.same up _ _ (by omega),localBoard,aim.correct _ _ _ _ _ _ (by omega) (by omega),
    helpers,show ((166:Int)+i-166).toNat=i by omega]

theorem template.body (d : Digit) (ds : List Digit) :
    Direction.Cascade.Match (frame (template d ds) 5930) (Direction.Cascade.compile (pair d) 166 ds) 166 ds.length :=
  fun _ lo hi => aim.correct _ _ _ _ _ _ (by omega) hi

def plain (x : Row) (d : Digit) (ds : List Digit) : Row :=
  fun i => if i<floorRay ds.length then x i else template d ds i

theorem plain.high (x : Row) (d : Digit) (ds : List Digit) (i : Int)
    (hi : floorRay ds.length≤i) : plain x d ds i=template d ds i := if_neg (by omega)

theorem plain.top (x : Row) (d : Digit) (ds : List Digit) (i : Int) (hi : 184≤i) :
    plain x d ds i=prepared false true false i := by
  rw [plain.high _ _ _ _ (by unfold floorRay;omega),template.top _ _ _ hi]

theorem plain.edge (x : Row) (d : Digit) (ds : List Digit) :
    Rightmost (shift (plain x d ds) 201) (stock 820) (-1) := by
  have same (i : Int) (hi : -1≤i) :
      shift (plain x d ds) 201 i=shift (prepared false true false) 201 i :=
    plain.top _ _ _ _ (by omega)
  have edge := prepared.edge false true false
  exact ⟨by rw [same _ (by decide)];exact edge.1,
    fun i hi => (same i (by omega)).trans (edge.2 _ hi)⟩

theorem Installed.plain (h : Installed x d ds) (i : Int) (hi : i<201) :
    x i=Transfer.plain x d ds i := by
  unfold Transfer.plain
  split
  · rfl
  exact h i (by omega) hi

theorem Installed.trace (h : Installed x d ds) (f : Timer x n false true false)
    (t : Nat) (ht : t<129280*n+5910) (i : Int) (lo : floorRay ds.length≤i) (hi : i<201) :
    frame x t i=frame (template d ds) t i :=
  (f.1.sameLower (Transfer.plain.edge x d ds) h.plain t (by unfold Direction.count;omega)
    i hi).trans (Ruler.same (Transfer.plain.high x d ds) t i lo)

theorem Installed.ready (h : Installed x d ds) (f : Timer x n false true false) :
    Ready x := by
  have eq (i : Int) (lo : 166≤i) (hi : i<184) :=
    h.trace f 5909 (by omega) i (by unfold floorRay;omega) (by omega)
  intro i hi
  have a := template.ready d ds i hi
  rw [←a,show 5910=5909+1 by decide,Ruler.add x,Ruler.add (template d ds),
    tick,tick,eq _ (by omega) (by omega),eq _ (by omega) (by omega),eq _ (by omega) (by omega)]

theorem mark (e : ∀ i≥184, z i=prepared false true false i) (n : Nat) :
    Timer (clear z (marker n)) n false true false := by
  apply (Direction.loadCount.ready n false true false).timer.copy
  intro i hi
  rw [clear,e i hi]
  rfl

theorem Installed.train (h : Installed x d ds) (f : Timer x n false true false) :
    Train (frame x 5930) 166 ds := by
  let y := clear (Transfer.plain x d ds) (marker 1)
  have p : Timer y 1 false true false := mark (Transfer.plain.top x d ds) 1
  have e (i : Int) (hi : i<201) : x i=y i :=
    (h.plain i hi).trans (if_neg (by unfold marker rightCell;omega)).symm
  have inst : Installed y d ds := fun i lo hi => (e i hi).symm.trans (h i lo hi)
  apply Direction.Cascade.compile.train (pair d) 166 ds _ (carry f (h.ready f)).2
  intro i lo hi
  exact (body f p e _ hi).trans ((inst.trace p 5930 (by decide) i lo (by omega)).trans
    (template.body d ds i lo hi))

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket.Transfer
