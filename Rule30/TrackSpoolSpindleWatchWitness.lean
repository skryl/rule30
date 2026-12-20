import Rule30.TrackSpoolSpindleWatchFixed

/-!
A five-lane witness. The only edit changes a single live Z marker
after tick 41. After 16+13k resident toggles, the contact selects an
X output and thereby the complete [0] or P branch of the command.
-/
namespace Rule30.TrackSpool.Spindle.Watch
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
open Reel (Plan)
set_option maxHeartbeats 6000000
set_option maxRecDepth 4800

def five (k : Nat) := List.replicate 5 (pilot k false)
def payload (e : Bool) : Word := [false,false,e,false,false]
def original (P : Word) (k : Nat) (D : Plan) := frame (bank P 1 k D (five k)) (elapsed k)
def altered (P : Word) (k : Nat) (D : Plan) :=
  frame (trial P 1 k D 2 (five k) true) (elapsed k-41)
def result (P : Word) (k : Nat) (D : Plan) (x : Row) := Reel.middle P x 1 (scale D k) 5

theorem zeroes (k : Nat) : inputWord k (five k)=payload false := by
  rw [five,inputWord,List.map_replicate,period]
  rfl

theorem branch (P : Word) (k : Nat) (D : Plan) (x : Row) (e : Bool)
    (h : Reel.Bank x P 1 D (payload e) (scale D k)) :
    result P k D x=Switch.source P (Track.emit P e) := by
  have t : Pass.depth (payload e)=1 := by
    rw [Pass.depth,show (payload e).length=5 by rfl,Switch.factor,dif_neg (by decide)]
  rw [←t] at h
  have g := h.selected (w:=payload e) (k:=0) (by change 5%4=1;decide)
  rw [t] at g
  change result P k D x=Switch.source P (Track.Select P (payload e) 0) at g
  rw [g]
  rw [Track.Select,show Track.pick (2^(0+2)) (2^(0+1)) (payload e)=[e] by
    rw [Track.pick,show ((payload e).length+2^(0+2)-1-2^(0+1))/2^(0+2)=1 by
      change (6:Nat)/4=1; decide,List.ofFn_succ,List.ofFn_zero];rfl,
    List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem toggled (P : Word) (k : Nat) (D : Plan) :
    let x := frame (bank P 1 k D (five k)) 41
    let y := trial P 1 k D 2 (five k) true
    let j := marker P 1 k D 2
    x j=false ∧ y j=true ∧ (∀l,l≠j → y l=x l) ∧
    result P k D (original P k D)=Switch.source P [false] ∧
    result P k D (altered P k D)=Switch.source P P := by
  have o := fired P 1 k D (five k)
  rw [zeroes] at o
  obtain ⟨a,b,z,t⟩ := cause (i:=2) (u:=five k) (s:=pilot k false) P 1 k D rfl true
  rw [zeroes,show (part k (pilot k false)).eval true=true from period k true] at t
  exact ⟨a,b,z,branch P k D _ false o,branch P k D _ true t⟩

theorem visits (P : Word) (k : Nat) (D : Plan) :
    let x := bank P 1 k D (five k)
    let j := Reel.atLane P 1 (scale D k) 2
    (∀i,i≤turns k → paper (frame x (time i)) j 8=input (turn (turn false (turns k)) i)) ∧
    paper (original P k D) j 8=input false ∧ paper (altered P k D) j 8=input true := by
  have h : (padded 1 k (five k))[2]?=some (pilot k false) := by
    rw [padded,List.getElem?_append_left (by rw [five,List.length_replicate];decide)]
    rfl
  have g := (lane P D h).1
  have e : (part k (pilot k false)).port (initial P 1 k D 2)-34=Reel.atLane P 1 (scale D k) 2 := by
    rw [Stage.atPort,initial,show (part k (pilot k false)).width=offset k by rfl,Int.add_sub_cancel]
  have u := g.ready.emit
  rw [e,show (turn (part k (pilot k false)).resident (part k (pilot k false)).cycles ^^
    (part k (pilot k false)).signal (pilot k false).drive)=false from period k false] at u
  have z := (g.switched true).2.2.2.2.1
  rw [←Stage.atPort,e,show (part k (pilot k false)).eval true=true from period k true] at z
  refine ⟨?_,u.literal,z.literal⟩
  intro i l
  have r := g.ready.read (i:=i) l
  rw [e] at r
  exact r.literal

end Rule30.TrackSpool.Spindle.Watch
