import Rule30.LampStopCarrier29MeterContact

/-! A generated digit acts immediately on the next raw cell. Counterfactual changes use one site only. -/
namespace Rule30.LampStop.Carrier29.Meter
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
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048
open Arithmetic

def sink (n i : Nat) : Int := -↑(n+tap i+1:Nat)

variable {x : Row} {n i j k t : Nat} {v : List Bool}

theorem Contact.digit (h : Contact x n i (2^j*k)) (e : j≤i) :
    x (sink n j+1)=decide (k%2=1) ∧ x (sink n j+2)=false := by
  have a : 3+j≤tap j := separation j
  have p : tap j≤tap i := by
    rcases Nat.eq_or_lt_of_le e with z|lt
    · rw [z];exact Nat.le_refl _
    exact Nat.le_of_lt (meter.increasing lt)
  have u := upper j k
  have s := (h.2 (tap j) (by omega)).trans u.2
  have r := (h.2 (tap j-1) (by omega)).trans (u.1 _ (by omega))
  rw [seed,decide_eq_false (by omega),Bool.false_xor,strip] at s
  rw [seed,decide_eq_false (by omega),strip] at r
  unfold sink
  rw [show -↑(n+tap j+1:Nat)+(1:Int)= -↑(n+tap j:Nat) by omega,
    show -↑(n+tap j+1:Nat)+(2:Int)= -↑(n+(tap j-1):Nat) by omega]
  exact ⟨s,r⟩

theorem Contact.write (h : Contact x n i (2^j*k)) (e : j≤i) :
    frame x 1 (sink n j)=(x (sink n j) ^^ decide (k%2=1)) := by
  have d := h.digit e
  rw [Three.drift x 0,Ruler.origin,d.1,d.2,Bool.or_false]

def invertDigit (x : Row) (n i : Nat) :=
  Quad.Pulse.Beat.Toggle.Meet.force x (n+tap i) (!x (sink n i+1))

theorem Contact.edited (h : Contact x n i (2^j*k)) (e : j≤i) :
    frame (invertDigit x n j) 1 (sink n j)=(!frame x 1 (sink n j)) := by
  have d := h.digit e
  have z : sink n j+1= -↑(n+tap j:Nat) := by unfold sink;omega
  rw [h.write e,Three.drift _ 0,Ruler.origin,invertDigit]
  unfold Quad.Pulse.Beat.Toggle.Meet.force
  rw [if_neg (by omega),if_pos z,if_neg (by omega),d.1,d.2,Bool.or_false]
  cases x (sink n j) <;> cases decide (k%2=1) <;> rfl

theorem gate (b : Bool) (h : v.count true=2^i*k) :
    let t := date (pad i v)
    let z := frame (load v i b) t
    let r := target v i
    let n := port (pad i v)
    Shows z n pulse ∧ z (r+1)=decide (k%2=1) ∧ z (r+2)=false ∧
    frame (load v i b) (t+1) r=(z r ^^ decide (k%2=1)) ∧
    frame (invertDigit z n i) 1 r=(!frame (load v i b) (t+1) r) := by
  dsimp only
  rw [Ruler.add]
  have a := seen v i b
  rw [h] at a
  have d := a.digit (Nat.le_refl i)
  exact ⟨a.1,d.1,d.2,a.write (Nat.le_refl i),a.edited (Nat.le_refl i)⟩

theorem sensitive {y : Row} (a : Contact x n i k) (b : Contact y n i (k+2^j))
    (e : j≤i) : y (sink n j+1)=(!x (sink n j+1)) ∧ x (sink n j+2)=y (sink n j+2) := by
  have d := meter.flip honest k j
  rw [←a.all j e,←b.all j e,strip,strip] at d
  have w := meter.same honest k j
  rw [state,state] at w
  have l : tap j≤tap i := by
    rcases Nat.eq_or_lt_of_le e with h|lt
    · rw [h];exact Nat.le_refl _
    exact Nat.le_of_lt (meter.increasing lt)
  have z := separation j
  have p := ((b.2 (tap j-1) (by omega)).trans (w _ (by change _<tap j;omega))).trans (a.2 _ (by omega)).symm
  unfold sink
  rw [show -↑(n+tap j+1:Nat)+(1:Int)= -↑(n+tap j:Nat) by omega,
    show -↑(n+tap j+1:Nat)+(2:Int)= -↑(n+(tap j-1):Nat) by omega]
  exact ⟨d,p.symm⟩

end Rule30.LampStop.Carrier29.Meter
