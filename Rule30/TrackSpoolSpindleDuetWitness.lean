import Rule30.TrackSpoolSpindleDuetSource

/-!
A minimal witness for a physically selected variable-length branch.
The middle of five independently prepared pairs supplies the only
surviving letter. At any chosen clock count, a one-cell intervention
changes the full output of an eight-rule command from [0] to P.
-/
namespace Rule30.TrackSpool.Spindle.Duet
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
open Reel (Plan)
set_option maxHeartbeats 4500000
set_option maxRecDepth 3000

def five (k : Nat) := List.replicate 5 (pilot k)
def payload (e : Bool) : Word := [false,false,e,false,false]
def original (P : Word) (k : Nat) (D : Plan) := frame (bank P 1 k D (five k)) (elapsed k)
def altered (P : Word) (k : Nat) (D : Plan) := frame (trial P 1 k D 2 (five k) false) 12
def output (P : Word) (k : Nat) (D : Plan) (x : Row) := Reel.middle P x 1 (scale D k) 5

theorem zeroes (k : Nat) : inputWord k (five k)=payload false := by
  rw [five,inputWord,List.map_replicate,period]
  rfl

theorem branch (P : Word) (k : Nat) (D : Plan) (x : Row) (e : Bool)
    (h : Reel.Bank x P 1 D (payload e) (scale D k)) :
    output P k D x=Switch.source P (Track.emit P e) := by
  have t : Pass.depth (payload e)=1 := by
    rw [Pass.depth,show (payload e).length=5 by rfl,Switch.factor,dif_neg (by decide)]
  rw [←t] at h
  have g := h.selected (w:=payload e) (k:=0) (by change 5%4=1;decide)
  rw [t] at g
  change output P k D x=Switch.source P (Track.Select P (payload e) 0) at g
  rw [g]
  rw [Track.Select,show Track.pick (2^(0+2)) (2^(0+1)) (payload e)=[e] by
    rw [Track.pick,show ((payload e).length+2^(0+2)-1-2^(0+1))/2^(0+2)=1 by
      change (6:Nat)/4=1; decide,List.ofFn_succ,List.ofFn_zero];rfl,
    List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem toggled (P : Word) (k : Nat) (D : Plan) :
    let x := frame (bank P 1 k D (five k)) (stamp k)
    let y := trial P 1 k D 2 (five k) false
    let j := marker P 1 k D 2
    x j=true ∧ y j=false ∧ (∀l,l≠j → y l=x l) ∧
    output P k D (original P k D)=Switch.source P [false] ∧
    output P k D (altered P k D)=Switch.source P P := by
  have o := fired P 1 k D (five k)
  rw [zeroes] at o
  obtain ⟨a,b,z,t⟩ := cause (i:=2) (u:=five k) (s:=pilot k) P 1 k D rfl false
  rw [zeroes] at t
  have e := period k
  change (!(true && pulse true (pilot k).2 k))=false at e
  simp only [Bool.true_and,Bool.not_eq_false'] at e
  exact ⟨a.trans e,b,z,branch P k D _ false o,branch P k D _ true t⟩

end Rule30.TrackSpool.Spindle.Duet
