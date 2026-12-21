import Rule30.LampStopCarrier29RimQuarterDuetBridgeLoop

/-! The old delay can still command its own neighboring pairs. Once two
further stage boundaries have been reached, changing that old high or even
the entire region farther east cannot alter any subsequent bank choice. -/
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

namespace Adjust.Quarter.Duet.Bridge
namespace Distance
open Rearm (Machine)

def Fixed (x y : Row) (q : Nat) := ∀i< -↑q,x i=y i

variable {x y : Row} {n q u k r i j : Nat} {a : Bank} {d : Bool} {s : RingScan.Tape}

theorem Fixed.cone (e : Fixed x y q) (t : Nat) (z : Int)
    (l : z+2*↑t< -↑q) : frame x t z=frame y t z := by
  apply light_cone
  intro r _ h
  exact e _ (by omega)

theorem Fixed.copy (e : Fixed x y q) (h : Machine (frame x u) n k s)
    (l : q+1+2*(u+29*k+4)≤n) : Machine (frame y u) n k s := by
  have f (t : Nat) (m : t<29*k+4) :
      trit (frame x u) n t=trit (frame y u) n t := by
    rw [Quad.Pulse.Beat.Toggle.trit,Quad.Pulse.Beat.Toggle.trit,←Ruler.add,←Ruler.add,
      e.cone _ _ (by omega),e.cone _ _ (by omega)]
  refine ⟨h.space,⟨h.live.aligned,fun t g => (f t (by omega)).symm.trans
    (h.live.prior _ g),?_⟩,?_⟩
  · intro t g
    have v := f (29*k+t) (by rw [show pulse.length=4 by rfl] at g;omega)
    rw [Quad.Pulse.Beat.Toggle.trit,Quad.Pulse.Beat.Toggle.trit,Ruler.add,Ruler.add] at v
    exact v.symm.trans (h.live.active t g)
  funext t
  change frame y u (-↑(n+t:Nat))=_
  rw [←e.cone _ _ (by omega)]
  exact congrFun h.west _

theorem bound (a : Bank) (r i : Nat) : value a r (i+1)≤a.length := by
  rw [value,Return.update,Return.tally,Pair.Twist.Sense.result]
  exact Nat.le_trans List.count_le_length (by rw [List.length_map];exact Nat.le_refl _)

theorem spacing (n r : Nat) (a : Bank) (l : 2≤i) (v : u≤elapsed false a) :
    n+9727+1+2*(u+29*code false (value a r (i+1))+4)≤rayAt n a (i+1) := by
  have g := Nat.mul_le_mul_left (span a) (by omega : 3≤i+1)
  have h := bound a r i
  rw [show elapsed false a=7768+22712*a.length by
    unfold elapsed moment cost;rw [show date false 0=6980 by rfl];omega] at v
  rw [rayAt,show code false (value a r (i+1))=16*value a r (i+1)+1 by rfl]
  have m : span a*3=3*(10841+31344*a.length) := by unfold span;omega
  omega

theorem past (h : Machine x n (code d r) (supply d a)) (l : 2≤i)
    (g : clockAt d a i≤u) (m : u≤clockAt d a (i+1))
    (e : Fixed (frame x u) y (n+9727)) :
    Machine (frame y (clockAt d a (i+1)-u)) (rayAt n a (i+1))
      (code false (value a r (i+1))) (supply false a) := by
  have b := onward h (i+1)
  rw [rowAt,phase,show clockAt d a (i+1)=u+(clockAt d a (i+1)-u) by omega,Ruler.add] at b
  apply e.copy b (spacing _ _ _ l _)
  rw [clockAt,show phase d i=false by cases i <;> first | rfl | omega]
  omega

theorem synchronized (h : Machine x n (code d r) (supply d a)) (l : 2≤i)
    (g : clockAt d a i≤u) (m : u≤clockAt d a (i+1))
    (e : Fixed (frame x u) y (n+9727)) (j : Nat) (v : i+1≤j) :
    Machine (frame y (clockAt d a j-u)) (rayAt n a j)
      (code false (value a r j)) (supply false a) := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le v
  clear v
  induction w with
  | zero => exact past h l g m e
  | succ w ih =>
    have b := (preserve (s:=stock a) (a:=a) ih).2.2
    have t : u≤clockAt d a (i+1+w) := by
      rw [timeLaw] at m
      rw [show i+1+w=i+w+1 by omega,timeLaw]
      exact Nat.le_trans m (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
    rw [←Nat.add_assoc,clockAt,show phase d (i+1+w)=false by rw [show i+1+w=i+w+1 by omega];rfl,show clockAt d a (i+1+w)+elapsed false a-u=
      clockAt d a (i+1+w)-u+elapsed false a by omega,Ruler.add,
      rayAt,Nat.mul_succ,←Nat.add_assoc,value,enter]
    exact b

end Distance
end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
