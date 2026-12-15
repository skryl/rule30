import Rule30.WatchHeadForkTail

/-! An effective finite patch, a fixed period of 3,495 cells on the
left, and zeros on the right. In particular the source accumulator
can change independently of all lower preparation. -/
namespace Rule30.HeadFork
open Packet Plan.Packed Ruler HeadChip
open HeadLift (beat drive Rail Quiet)
open Quad.Glider.Courier (Below pull paste)

structure Code where
  initial : Bool
  stages : Script
  finalJobs : Program

def Code.valid (c : Code) := HeadFork.valid c.initial c.stages
def Code.out (c : Code) := output c.initial c.stages
def Code.seed (c : Code) : Row := fun i =>
  if i<0 then layout 0 c.stages c.finalJobs i
  else if i<5 then (marker c.initial).testBit i.toNat else false

def Code.pad (c : Code) := (15-(c.finalJobs.length+3*duration c.stages)%15)%15
def Code.width (c : Code) := span c.stages+962*c.finalJobs.length+
  233*(duration c.stages+c.pad)
def Code.cells (c : Code) :=
  List.ofFn fun i : Fin (c.width+5) => c.seed (↑i.val-↑c.width)

def install (f : List Bool → Code) : Encoding where
  left := outside
  right := zero
  start := fun w => -↑(f w).width
  data := fun w => (f w).cells

theorem Code.ready (c : Code) : Running c.seed 0 c.initial c.stages c.finalJobs := by
  constructor
  · intro i l
    rw [seed,if_neg (by omega),if_pos (by omega),show ((0:Int)+↑i).toNat=i by omega]
  intro i l
  rw [seed,if_pos l]

theorem Code.independent (c : Code) (q : Bool) (i : Int) (e : i≠3) :
    { c with initial := q }.seed i=c.seed i := by
  rw [seed,seed]
  dsimp only
  split
  · rfl
  split
  · have m : ∀ v r : Bool,∀ u : Fin 5,u.val≠3 →
        (marker v).testBit u.val=(marker r).testBit u.val := by decide +kernel
    exact m q c.initial ⟨i.toNat,by omega⟩ (by dsimp;omega)
  rfl

theorem plain {x : Row} {j : Int} {us : Program} (h : Deck x j 8 (load us blank)) :
    Deck x (j-962*↑us.length) (8+37*us.length) blank := by
  apply read_deck
  intro i
  rw [←read_load,←deckRead h]
  congr 1
  omega

theorem Code.background (c : Code) (g : c.valid) : Deck c.seed (-↑c.width) 8 blank := by
  have e := c.ready.after g
  have r := skip (rewind (plain e.2)) c.pad
  rw [show -(↑c.width:Int)=0-↑(span c.stages)-962*↑c.finalJobs.length-
      233*↑(duration c.stages)-233*↑c.pad by unfold width;omega]
  apply r.phase
  unfold pad
  omega

theorem Code.left (c : Code) (g : c.valid) (j : Int) (l : j< -↑c.width) :
    c.seed j=outside.read (-↑c.width-j-1).toNat := by
  have k := deckRead (c.background g) (-↑c.width-j-1).toNat
  rw [show -↑c.width-1-↑(-↑c.width-j-1).toNat=j by omega] at k
  rw [k,←edge [],show HeadChip.width []=0 by decide,Nat.zero_add]
  rfl

theorem realization (f : List Bool → Code) (w : List Bool) (g : (f w).valid) :
    (install f).row w=(f w).seed := by
  funext i
  let c := f w
  change (if i< -↑c.width then outside.read (-↑c.width-i-1).toNat else
    let k := (i- -↑c.width).toNat
    if h : k<c.cells.length then c.cells.get ⟨k,h⟩
    else zero.read (k-c.cells.length))=c.seed i
  split
  · exact (c.left g _ (by omega)).symm
  dsimp only
  split
  · simp only [Code.cells,List.get_eq_getElem,List.getElem_ofFn]
    rw [show (↑(i- -↑c.width).toNat:Int)-↑c.width=i by omega]
  rename_i h
  simp only [Code.cells,List.length_ofFn] at h
  rw [zero_read,Code.seed,if_neg (by omega),if_neg (by omega)]

theorem physical (f : List Bool → Code) (w : List Bool) (g : (f w).valid) :
    let c := f w
    Live (frame ((install f).row w) (duration c.stages)) (-↑(span c.stages))
      c.out (load c.finalJobs blank) := by
  rw [realization f w g]
  simpa only [Int.zero_sub] using (f w).ready.after g

end Rule30.HeadFork
