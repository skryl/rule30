import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRoad

/-! Direct concatenation of carrier words.
Each slot is initialized in its own phase. Only the two selector
literals, the requested displacement and the table occur here. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route

open Rearm (West)
open Tile (Cells Fresh)

def sockets : Nat → Nat → RingScan.Tape → RingScan.Tape
  | 0,_,s => s
  | z+1,p,s => Rec.concat (Carrier29.word false p).testBit 715 (sockets z (p+5) s)

def places : Nat → Nat → RingScan.Tape → RingScan.Tape
  | 0,p,s => Rec.concat (Pair.Op.release.word p).testBit 199 s
  | r+1,p,s => Rec.concat (Pair.Op.use.word p).testBit 481 (places r (p+4) s)

def supply (r : Nat) (v : Cells) :=
  places r 16 (sockets (compensate r) (17+4*r) (Tile.Board.west v))

def memory (a b : Bool) (r : Nat) (v : Cells) :=
  Rec.concat (sensor a).testBit 2075 (Rec.concat (code b).testBit 763 (supply r v))

variable {x : Row} {n r z m p w : Nat} {s : RingScan.Tape} {a b : Bool} {v : Cells}

theorem cut (h : West x n=Rec.concat w.testBit m s) :
    Strip x n m w ∧ West x (n+m)=s := by
  constructor
  · intro i d
    rw [h,Rec.concat,if_pos d]
  rw [show West x (n+m)=drop (West x n) m by funext i;simp [West,drop,Nat.add_assoc],
      h,Rec.tail]

theorem fromPads (h : West x n=sockets z p s) :
    Packed x n p (List.replicate z false) ∧ West x (n+715*z)=s := by
  induction z generalizing n p with
  | zero => exact ⟨trivial,h⟩
  | succ z ih =>
    rw [sockets] at h
    obtain ⟨e,u⟩ := cut h
    rw [List.replicate_succ,show n+715*(z+1)=n+715+715*z by omega]
    exact ⟨⟨e,(ih u).1⟩,(ih u).2⟩

theorem fromUses (h : West x n=places r p s) :
    Pair.Stack x n p (path r) ∧ West x (n+199+481*r)=s := by
  induction r generalizing n p with
  | zero =>
    rw [places] at h
    obtain ⟨e,u⟩ := cut h
    exact ⟨⟨e,trivial⟩,u⟩
  | succ r ih =>
    rw [places] at h
    obtain ⟨e,u⟩ := cut h
    rw [path,List.replicate_succ,List.cons_append,
      show n+199+481*(r+1)=n+481+199+481*r by omega]
    exact ⟨⟨e,(ih u).1⟩,(ih u).2⟩

theorem full (h : West x n=memory a b r v) :
    Strip x n 2075 (sensor a) ∧ Strip x (n+2075) 763 (code b) ∧ Road x n r v ∧
    West x (n+width r)=Tile.Board.west v := by
  rw [memory] at h
  obtain ⟨g,c⟩ := cut h
  obtain ⟨d,y⟩ := cut c
  rw [supply] at y
  obtain ⟨b',k⟩ := fromUses y
  obtain ⟨u,f⟩ := fromPads k
  rw [show n+2075+763+199+481*r+715*compensate r=n+width r by unfold width;omega] at f
  refine ⟨g,d,⟨b',u,?_⟩,f⟩
  intro j i l
  change x (-↑(n+width r+3741*j+i:Nat))=_
  rw [Nat.add_assoc]
  change West x (n+width r) (3741*j+i)=_
  rw [f,Tile.Board.west,show (3741*j+i)/3741=j by omega,show (3741*j+i)%3741=i by omega]

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route
end Rule30.LampStop.Carrier29.Rim
