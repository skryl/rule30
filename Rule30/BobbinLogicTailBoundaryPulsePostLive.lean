import Rule30.BobbinLogicTailBoundaryPulsePostGuard

/-! One physical clock runs forever. Every finite variant has
identical exteriors and agrees on the full observed trace through
its positive countdown, then writes the forbidden detector word.
Only the finite initial patch differs. -/
namespace Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option Elab.async false

def front := prefixTape [false,false,false,false] stock
def forever : Row := HiddenTile.Fir.view (Toggle.board front) (-20)
def init : Option Nat → Row
  | none => forever
  | some m => input m
def limit : Option Nat → Nat
  | none => 20
  | some m => Loop.shift (7*m)

variable {x : Row} {m t : Nat} {i : Int}

theorem commonWest (m : Option Nat) (k : Nat) :
    init m (-↑(36+k:Nat))=stock k := by
  cases m with
  | some m => exact Echo.west _ _
  | none =>
    have e := Field.late [false,false,false,false] stock k
    rw [show Field.width [false,false,false,false]=56 by rfl] at e
    rw [init,forever,HiddenTile.Fir.view,Toggle.board,if_neg (by omega),
      show (-((-20:Int)+ -↑(36+k:Nat))).toNat=56+k by omega]
    exact e

theorem commonEast (m : Option Nat) (j : Int) (d : ↑(limit m)<j) :
    init m j=Three.wind 4 j := by
  cases m with
  | some n => exact Echo.east _ _ d
  | none =>
    rw [limit] at d
    rw [init,forever,HiddenTile.Fir.view,Toggle.board,if_pos (by omega),
      Three.wind,Three.wind,Three.phaseBit,Three.phaseBit,
      show (-20+j-1).toNat%20=(j-1).toNat%20 by omega]

theorem repeats : frame forever 12=forever := by
  have q := installed front
  have u : frame (Toggle.board front) 12=Toggle.board front := by
    funext j
    by_cases l : 0<j
    · exact (periodic q.1 1 j l).trans (q.1 j l).symm
    have g := Toggle.clock q.1 1
    rw [q.2,stack,Field.cycle (show Stable front from prepend _ stable)] at g
    have e := congrFun (g.trans q.2.symm) (-j).toNat
    rw [western,western,show -↑(-j).toNat=j by omega] at e
    exact e
  funext i
  rw [forever,Ruler.frame,HiddenTile.Fir.view_run,HiddenTile.Fir.view,
    HiddenTile.Fir.view,←Int.add_assoc]
  exact congrFun u _

theorem clock (t : Nat) : frame forever (t+12)=frame forever t := by
  rw [Nat.add_comm,Ruler.add,repeats]

theorem quiet (t : Nat) : ¬detector.fires (Rule30.run forever t) := by
  apply forbidden
  have g := congrFun (clock t) (-795-↑t)
  rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel,
    show -795-↑t+↑(t+12:Nat)= -795+(↑(12:Nat):Int) by omega,run_add] at g
  exact g

theorem agree (l : t<start m+12) (q : i≤ -574) :
    Rule30.run (input m) t i=Rule30.run forever t i := by
  induction t using Nat.strongRecOn generalizing i with
  | ind t ih =>
    by_cases y : t<12
    · have h (j : Int) (e : j≤ -(↑(36:Nat):Int)) : input m j=forever j := by
        have a := (commonWest (some m) ((-j).toNat-36)).trans
          (commonWest none ((-j).toNat-36)).symm
        rw [show -↑(36+((-j).toNat-36):Nat)=j by omega] at a
        exact a
      have g := shield h t (r:=i-↑t) (by omega)
      rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel] at g
      exact g
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt y)
    rw [Nat.add_comm 12 u]
    have a := guarded (r:=i-↑(u+12:Nat)) (m:=m) (t:=u) (by omega) (by omega)
    have b := congrFun (clock u) (i-↑(u+12:Nat))
    rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel] at a b
    rw [a,b]
    exact ih _ (by omega) (by omega) (by omega)

theorem high (j : Nat) : Rule30.run forever (sampleTime j) station=true := by
  rw [←agree (m:=j+1) (by unfold sampleTime start;omega) (by unfold station;omega),
    observed (by omega),decide_eq_true (by omega)]

theorem contrast (m : Option Nat) :
    detector.eventually (init m) ↔ m.isSome=true := by
  cases m with
  | none => exact iff_of_false (fun ⟨t,h⟩ => quiet t h) (by decide)
  | some m => exact iff_of_true ⟨_,observedBreak m⟩ rfl

end Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
