import Rule30.LampStopCarrier29RimQuarterDuetBridgeQGate
import Rule30.LampStopCarrier29RimQuarterDuetBridgeNandBank

/-! A single command stock can choose a continuation on any
appointed test. Independently of that appointment, every earlier and
later raw test up to the true count still passes through the same NAND
in the unmodified Rule 30 orbit. -/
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
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge.Rings.Q
open Rearm (West Machine)
open Binary.Double (one)
open Rapid (bit)

def rewind (t : Nat) := (List.range t).map Carrier29.clock
def out (b : Bool) (t : Nat) :=
  let z := advance (rewind t) (code b)
  Growth.triple (z.testBit 2) (z.testBit 3)
def history (b : Bool) (j : Nat) := (List.range (29*j)).map (out b)
def install (b : Bool) (j : Nat) (s : RingScan.Tape) :=
  Rearm.prep (code b) 4 (history b j++lead) s

variable {x : Row} {n r j t : Nat} {s : RingScan.Tape} {b : Bool}

theorem stock (e : West x n=install b j s) : Strip x n 4 (code b) := by
  intro i h
  rw [e,install,Rearm.prep,Rec.concat,if_pos h]

theorem prior (a : Arrival x n 0 (29*r)) (e : Strip x n 4 (code b)) (l : t≤29*r) :
    trit x (n+4) t=out b t := by
  have f : Shows x n (rewind t) := by
    intro i h
    simp only [rewind,List.getElem_map,List.getElem_range]
    have g : i<t := by simpa [rewind] using h
    exact (a.prior i (by omega)).trans (clock_congr (by omega))
  have z := e.apply f
  rw [show (rewind t).length=t by simp [rewind]] at z
  rw [Quad.Pulse.Beat.Toggle.trit,
    show (2:Int)-↑(n+4:Nat)= -↑(n+2:Nat) by omega,
    show (1:Int)-↑(n+4:Nat)= -↑(n+3:Nat) by omega]
  unfold out
  congr 1
  · exact z 2 (by decide)
  exact z 3 (by decide)

theorem past (a : Arrival x n 0 (29*r)) (e : Strip x n 4 (code b)) (l : j≤r) :
    Shows x (n+4) (history b j++lead) := by
  intro i h
  have y : (history b j).length=29*j := by simp [history]
  by_cases k : i<29*j
  · rw [List.getElem_append_left (by omega)]
    simp only [history,List.getElem_map,List.getElem_range]
    exact prior a e (by omega)
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt k)
  rw [List.getElem_append_right (by omega),Quad.Pulse.Beat.Toggle.trit,Ruler.add]
  simp only [y,
    Nat.add_sub_cancel_left]
  exact (act (periodic a e l).1).1 p (by rw [List.length_append,y] at h;omega)

theorem returns (g : Machine x n r (install b j s)) (i : Nat) (l : i≤r) :
    bit (frame x (29*i)) n=decide (i=r) ∧
    bit (frame x (29*i+2)) (n+4)=one (decide (i=r)) b :=
  (periodic g.live (stock g.west) l).2

theorem ready (g : Machine x n r (install b j s)) (l : j≤r) :
    bit (frame x (29*j+2)) (n+4)=one (decide (j=r)) b ∧
    West (frame x (29*j+2)) (n+4)=s := by
  have h := past g.live (stock g.west) l
  have f := Rearm.release (by omega) h (Rearm.farther g.west)
  rw [show (history b j++lead).length=29*j+2 by simp [history,lead]] at f
  exact ⟨(returns g _ l).2,f⟩

theorem run {ds : List Bool} {q : Bank}
    (g : Machine x n r (install b j (Binary.Nand.setup ds q s))) (l : j≤r) :
    Machine (frame x (29*j+2+Binary.Nand.date ds q)) (n+4+Binary.Nand.widthAt ds q)
      (Bridge.code false (Binary.Nand.tally ds q (one (decide (j=r)) b))) s := by
  obtain ⟨f,w⟩ := ready g l
  rw [Ruler.add x (29*j+2),←f]
  exact Binary.Nand.run w

end Adjust.Quarter.Duet.Bridge.Rings.Q
end Rule30.LampStop.Carrier29.Rim
