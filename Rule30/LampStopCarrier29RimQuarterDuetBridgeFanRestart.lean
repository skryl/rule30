import Rule30.LampStopCarrier29RimQuarterDuetBridgeFanAfter

/-! A physical restart after the gate. Defining time
zero by the unknown arrival of this gate, the next register has
lag exactly zero or one. Every unused cell is in its original
phase, with no dependence on the old lag in its preparation. -/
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

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Tile

open Rearm (West)

def suffix (v : Cells) (j : Nat) : Cells := fun i => v (j+1+i)

variable {x y : Row} {v : Cells} {j n k : Nat}

theorem lag_advance (v : Cells) (j i : Nat) : lag v j+91≤lag v (j+1+i) := by
  induction i with
  | zero => rw [Nat.add_zero,lag,cost];omega
  | succ i ih => rw [←Nat.add_assoc,lag];omega

theorem Stock.returned (s : Stock x n v) (l : 2≤n) (a : Arrival x n 0 (29*k)) (j : Nat) :
    Stock (frame x (29*(k+lag v j+91))) (n+3741*j+3741) (suffix v j) := by
  intro i
  have f := s.move l a (j+1+i)
  have e := lag_advance v j i
  have q : Before x (n+3741*(j+1+i)) 0 (29*(k+lag v j+91)) :=
    fun r h => f.prior r (by omega)
  rw [show n+3741*j+3741+3741*i=n+3741*(j+1+i) by omega]
  apply (pass _).ready (s _) q
  rw [show 29*(k+lag v j+91)%29=0 by omega,suffix]
  cases v (j+1+i) <;> decide +kernel

theorem Stock.copy (s : Stock x n v) (g : West x n=West y n) : Stock y n v := by
  intro i
  rw [Cell,Strip,←farther g (m:=n+3741*i) (by omega)]
  exact s i

theorem Stock.restart (s : Stock x n v) (l : 2≤n) (a : Arrival x n 0 (29*k)) (j : Nat)
    (e : Bool) :
    let z := next x (n+3741*j) (k+lag v j) e
    Arrival z (n+3741*j+3741) 0 (29*(v j ^^ e).toNat) ∧
    Stock z (n+3741*j+3741) (suffix v j) := by
  have g := s.atCell l a j
  obtain ⟨u,h⟩ := (s j).release g e
  exact ⟨u,(s.returned l a j).copy h.symm⟩

/-- An optional diagnostic at one *fixed physical site*. -/
def change (x : Row) (e : Bool) : Row :=
  if e then fun i => if i= -469 then !(x i) else x i else x

theorem aligned (x : Row) (v : Cells) (j : Nat) (e : Bool) :
    tap (frame x 6) (2+3741*j) (address v j+lag v j) e =
      Sensor.translate (change (run x (date j)) e) ↑(date j) := by
  rw [tap,balance,←Ruler.add,show 6+(1019+29*(129*j))=date j by unfold date;omega]
  funext i
  cases e
  · rfl
  simp only [flip,change,Sensor.translate,Ruler.frame,if_true]
  simp only [show i+↑(date j)= -469 ↔ i= -↑(2+3741*j+1430+62:Nat) by unfold date;omega]

theorem move (x : Row) (j t : Nat) (i : Int) :
    frame (Sensor.translate x ↑j) t i=frame x t (i+↑j) := by
  rw [Ruler.frame,Sensor.move,Ruler.frame,show i+↑t+↑j=i+↑j+↑t by omega]

theorem trace (x : Row) (j t n r : Nat) :
    trit (frame (Sensor.translate x ↑j) t) (n+j) r=trit (frame x t) n r := by
  rw [Quad.Pulse.Beat.Toggle.trit,Quad.Pulse.Beat.Toggle.trit,←Ruler.add,←Ruler.add,move,move,
    show (2:Int)-↑(n+j:Nat)+↑j=2-↑n by omega,show (1:Int)-↑(n+j:Nat)+↑j=1-↑n by omega]

theorem centered {t : Nat}
    (h : Arrival (frame (Sensor.translate x ↑j) t) (n+j) 0 (29*k) ∧
      Stock (frame (Sensor.translate x ↑j) t) (n+j) v) :
    Arrival (frame x t) n 0 (29*k) ∧ Stock (frame x t) n v := by
  refine ⟨⟨h.1.aligned,?_,?_⟩,?_⟩
  · intro i l
    rw [←trace _ j]
    exact h.1.prior _ l
  · intro i l
    have g := h.1.active i l
    rw [←Ruler.add,trace,Ruler.add x t (29*k)] at g
    exact g
  intro m i l
  have g : frame (Sensor.translate x ↑j) t (-↑(n+j+3741*m+i:Nat))=
      (word (v m)).testBit i := h.2 m i l
  rw [move,show (-↑(n+j+3741*m+i:Nat):Int)+↑j= -↑(n+3741*m+i:Nat) by omega] at g
  exact g

theorem Fresh.restart (s : Fresh x 2 v) (a : Arrival x 2 23 (6+29*address v j)) (e : Bool) :
    let z := frame (change (run x (date j)) e) 1620
    Arrival z 2718 0 (29*(v j ^^ e).toNat) ∧ Stock z 2718 (suffix v j) := by
  have h := (s.boot (fun _ l => a.prior _ (by omega))).restart (by decide) (Rearm.ready a) j e
  dsimp only [next] at h
  rw [aligned,show 2+3741*j+3741=2718+date j by unfold date;omega] at h
  exact centered h

theorem Fresh.reached (s : Fresh x 2 v) (a : Arrival x 2 23 (6+29*address v j)) :
    let z := frame (run x (date j)) 1620
    Arrival z 2718 0 (29*(v j).toNat) ∧ Stock z 2718 (suffix v j) := by
  have h := s.restart a false
  simp only [Bool.xor_false,change,Bool.false_eq_true,if_false] at h
  exact h

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Tile
end Rule30.LampStop.Carrier29.Rim
