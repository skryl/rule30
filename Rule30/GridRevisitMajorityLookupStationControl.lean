import Rule30.GridRevisitMajorityLookupStation

/-!
All address lengths share the same physical trial positions for the selected bit, its next OR and the increment.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Visit Visit.Quad.Pulse.Beat.Toggle.Meet.Lane Echo
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

open Twin.Stage
open Field.Pair.Trio
open Field.Pair.Trio.Logic
set_option exponentiation.threshold 2048

namespace Signed

variable {x s : Tape} {w : Tape → Tape} {n i j k : Nat} {b neg a : Bool}

namespace Lookup
variable {p v : List Op} {u : Input} {m c : Nat}
variable {d e : Input}

namespace Station

def effect (x : Row) (t : Nat) (z a : Bool) :=
  let y:=Rec.trial x t 0 z
  Rule30.run y 168 (-78)=(z || a) ∧ Rule30.run y 172 (-74)=true ∧
    Rule30.run y 336 (-156)=true ∧ Rule30.run y 340 (-152)=(!(z || a))

theorem placed (p : List Op) (m : Nat) (u d e : Input) (w : j<m) (z : Bool)
    (t k : Nat) (r : 2*t≤Edge.cut p j+k) (l : k≤492) :
    let y := Rec.trial (board p m u d e) (date p j) 0 z
    let n := 12*(3+14*(p.length+4*j+1)+26*j)
    Rule30.run y t (↑t-↑k)=
      steps (Edge.press (steps (Edge.raw p m u d e) n) (Edge.cut p j) z) t (Edge.cut p j+k) := by
  have s := (sizes p m).1
  have c : origin m=↑(Script.center (start p m).length)+↑(date p j)-↑(Edge.cut p j) := by
    unfold origin Script.center date Edge.cut Script.port
    omega
  have a : 8+date p j=12*(3+14*(p.length+4*j+1)+26*j)+5 := by unfold date;omega
  have q : Edge.cut p j+k≤Script.port (start p m).length := by unfold Edge.cut Script.port;omega
  have h : Rec.trial (board p m u d e) (date p j) 0 z=
      HiddenTile.Fir.view (Rec.trial (row p m u d e) (date p j) (origin m) z) (origin m) := by
    funext i
    rw [Rec.trial,board,HiddenTile.Fir.view_run,HiddenTile.Fir.view,HiddenTile.Fir.view,Rec.trial]
    split <;> split <;> first | rfl | omega
  dsimp only
  rw [h,HiddenTile.Fir.view_run,HiddenTile.Fir.view,c,show
      ↑(Script.center (start p m).length)+↑(date p j)-↑(Edge.cut p j)+(↑t-↑k)=
      (↑(Script.center (start p m).length):Int)+↑(date p j)+↑t-↑(Edge.cut p j+k:Nat) by omega]
  rw [row,Edge.trialRay _ _ _ _ _ _ _ r q,a,steps_add]
  rfl

theorem control (l : Safe p u 0) (d e : Input) (w : j<m) (a : 26*j=address p u) (z : Bool) :
    effect (board p m u d e) (date p j) z (e j) := by
  obtain ⟨h,s,t⟩ := Edge.reach l d e w
  have r := Edge.trial (by unfold Edge.cut Script.port;omega) h t z
  rw [←a] at r
  have q (t k : Nat) (a : 2*t≤318+k) (b : k≤492) :=
    placed p m u d e w z t k (by unfold Edge.cut Script.port;omega) b
  dsimp only [effect]
  rw [show (-78:Int)=↑(168:Nat)-↑(246:Nat) by omega,q 168 246 (by decide) (by decide),
      show (-74:Int)=↑(172:Nat)-↑(246:Nat) by omega,q 172 246 (by decide) (by decide),
      show (-156:Int)=↑(336:Nat)-↑(492:Nat) by omega,q 336 492 (by decide) (by decide),
      show (-152:Int)=↑(340:Nat)-↑(492:Nat) by omega,q 340 492 (by decide) (by decide)]
  exact r

end Station
end Lookup
end Signed

end Rule30.Grid.Revisit.Majority
