import Rule30.ComplexityBoundaryOrbit

/-!
A genuine change immediately before a long train. The delay only needs
to hold from that change through the train. The cuts may be embedded in
any row, including one with two nonblank infinite tails.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (trit)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 2200000

namespace Field.Lift.Border
variable {x : Row} {r w d t l p q s : Nat} {a : Ray}

theorem shift (x : Row) (r s t : Nat) :
    trit (frame x s) r t=trit x r (s+t) := by
  rw [trit,trit,Ruler.add]

theorem segmentAt (h : ∀j, j+d≤l → trit x (r+w) (s+(j+d))=trit x r (s+j)) :
    Delay (frame x s) r w d l := by
  intro j e
  rw [shift,shift,h j e]

theorem ends (h : ∀j, j+d≤l → trit x (r+w) (s+(j+d))=trit x r (s+j))
    (pos : 0<d) (cyc : Cycle a p) (pp : 0<p)
    (e : ∀i<l,trit x r (s+(l-i))=a i) (m : trit x r s≠a l) :
    l<p*2^w+d := by
  by_cases b : l<p*2^w+d
  · exact b
  have u : Same (past (frame x s) r l) a (p*2^w+d) := by
    intro i f
    rw [past,shift,e i (by omega)]
  have z := ordinary (segmentAt h) pos cyc pp (by omega) u 0 (by omega)
  rw [shift,Nat.add_zero,Nat.sub_zero] at z
  exact False.elim (m z)

theorem qEnds (h : ∀j, j+d≤l → trit x (r+w) (s+(j+d))=trit x r (s+j))
    (pos : 0<d) (e : ∀i<l,trit x r (s+(l-i))=clock (i+q))
    (m : trit x r s≠clock (l+q)) : l<47*w+22+d+(12-q%12)%12 := by
  let a := (12-q%12)%12
  by_cases b : l<47*w+22+d+a
  · exact b
  have z (i : Nat) : clock (i+a+q)=clock i := by
    unfold clock
    rw [show (i+a+q)%12=i%12 by unfold a;omega]
  have u : Same (past (frame x s) r (l-a)) clock (47*w+22+d) := by
    intro i f
    rw [past,shift,show l-a-i=l-(i+a) by omega,e (i+a) (by omega),z]
  have g : Delay (frame x s) r w d (l-a) :=
    fun j e => segmentAt h j (by omega)
  have y := twelve g pos (by omega) u 0 (by omega)
  rw [shift,Nat.add_zero,Nat.sub_zero] at y
  apply False.elim
  apply m
  rw [y,←z (l-a),Nat.sub_add_cancel (by omega)]

theorem anyPhase (h : ∀j, j+d≤l → trit x (r+w) (s+(j+d))=trit x r (s+j))
    (pos : 0<d) (e : ∀i<l,trit x r (s+(l-i))=clock (i+q))
    (m : trit x r s≠clock (l+q)) : l<47*w+33+d := by
  have v := qEnds h pos e m
  omega

end Field.Lift.Border
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
