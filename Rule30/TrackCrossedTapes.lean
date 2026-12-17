import Rule30.TrackCrossedPrefix

/-! A fixed sparse embedding of the next two complete generations.
Both positions of every one-hot pair and all zero padding are actual
cells. The only omitted slots are entirely zero. -/
namespace Rule30.TrackCrossed
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open TrackBrake (Holds digit trim)
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

def pad (x : Row) (z : Int) (n : Nat) := (List.range n).map fun i : Nat => x (z+i)
def recordY (x : Row) (z : Int) := trim (pad x (z-171) 2 ++ [x z,x (z+1)] ++ pad x (z-169) 8)
def recordX (x : Row) (z p : Int) := trim ([x z,x (z+212)] ++ pad x p 6)
def tapeY (x : Row) :=
  recordY x 811 ++ recordY x 871 ++ recordY x 1644 ++ recordY x 1704
def tapeX (x : Row) := recordX x 1530 1145 ++ recordX x 2251 1219

def group (a : Mode) : Word := [letter a] ++ if extra a then [true] else []
def incoming (a b : Mode) := group a ++ group b

theorem exact_words (a b : Mode) :
    tapeY (digit (stored a b))=TrackKiln.ledger (incoming a b) ∧
    tapeX (digit (last a b))=Weave.input (Track.thin (incoming a b)) := by
  decide +revert +kernel

variable {x : Row} {u : Nat} {a b : Mode}

theorem pad_eq (g : Holds x 2464 u) (j : Int) (n : Nat) (l : j+n≤2464) :
    pad x j n=pad (digit u) j n := by
  apply List.map_congr_left
  intro i v
  exact g _ (by have := List.mem_range.mp v;omega)

theorem sameY (g : Holds x 2464 u) (j : Int) (l : j<2463) :
    recordY x j=recordY (digit u) j := by
  rw [recordY,recordY,pad_eq g _ _ (by omega),pad_eq g _ _ (by omega),
    g j (by omega),g (j+1) (by omega)]

theorem sameX (g : Holds x 2464 u) (j p : Int) (l : j≤2251) (r : p≤2458) :
    recordX x j p=recordX (digit u) j p := by
  rw [recordX,recordX,pad_eq g _ _ (by omega),g j (by omega),g (j+212) (by omega)]

theorem assemblies (g : Holds x 2464 (patch (letter a) (letter b))) :
    tapeY (held x a b)=TrackKiln.ledger (incoming a b) ∧
    tapeX (received x a b)=Weave.input (Track.thin (incoming a b)) := by
  obtain ⟨_,_,h,r⟩ := evolutions g
  rw [tapeY,sameY h 811 (by decide),sameY h 871 (by decide),sameY h 1644 (by decide),
    sameY h 1704 (by decide),tapeX,sameX r 1530 1145 (by decide) (by decide),
    sameX r 2251 1219 (by decide) (by decide)]
  exact exact_words _ _

theorem ordinary_words (w : Word) :
    let a := atIndex w 2
    let b := atIndex w 6
    let z := TrackFork.expansion true a ++ TrackFork.expansion true b
    tapeY (TrackBrake.view (row w) 284)=TrackKiln.ledger z ∧
    tapeX (TrackBrake.view (row w) 1152)=Weave.input (Track.thin z) := by
  have t (c : Bool) : letter (ordinary c)=c := by cases c <;> rfl
  have u (c : Bool) : group (ordinary c)=TrackFork.expansion true c := by cases c <;> rfl
  have h := assemblies (x:=row w) (a:=ordinary (atIndex w 2)) (b:=ordinary (atIndex w 6))
    (by rw [t,t];exact base w)
  rw [(unedited ..).1,(unedited ..).2,incoming,u,u] at h
  exact h

end Rule30.TrackCrossed
