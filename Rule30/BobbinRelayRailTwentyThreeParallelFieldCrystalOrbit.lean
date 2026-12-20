import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalStation
import Rule30.GridRevisitVisitQuadPulseBeatMeetView

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A pair of true physical histories is enough to launch the crystal.
The eastern half-line is otherwise entirely arbitrary.
-/

namespace Field.Crystal
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}
open Rule30.Grid.Revisit.Visit
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (Shows)
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet

variable {y : Row} {b : Bool}

theorem orbit (hn : 2≤n) (h : Shows y n ((stack (4*i+b.toNat)).reverse++face))
    (d : drop (Three.western y) n=load stock) (k : Nat) :
    let z := frame y (444+54*k)
    Shows z (n+717+82*k) (film pulse48.reverse i (front b)) ∧
    drop (Three.western z) (n+717+82*k)=stock := by
  let m := 1000+2*(444+54*k)+96*i
  have v := Lane.view y m
  have f := (v.history hn (u:=(stack (4*i+b.toNat)).reverse++face)
    (by rw [List.length_append,List.length_reverse,stack,train_size,show face.length=26 by rfl]
        unfold m;cases b <;> simp <;> omega)).mpr h
  obtain ⟨u,r⟩ := perpetual (i:=i) (b:=b) (by omega) f
    ((v.tail (w:=n) (by omega)).trans d) k
  rw [show m+n+717+82*k=m+(n+717+82*k) by omega] at u r
  dsimp only
  refine ⟨((v.advance _).history (by omega) ?_).mp u,?_⟩
  · rw [film,List.length_append,List.length_reverse,train_len,show pulse48.reverse.length=48 by rfl]
    have l : (front b).length≤97 := by cases b <;> decide
    unfold m;rw [List.length_nil];omega
  exact ((v.advance _).tail (by unfold m;omega)).symm.trans r

theorem point (hn : 2≤n) (h : Shows y n ((stack (4*(7*m)+b.toNat)).reverse++face))
    (d : drop (Three.western y) n=load stock) (l : j≤m) :
    Rule30.run y (539+984*j) (-↑(n+177 : Nat))=(!b || decide (j<m)) := by
  let r := 1000+2000*m
  have v := Lane.view y r
  have f := (v.history hn (u:=(stack (4*(7*m)+b.toNat)).reverse++face)
    (by rw [List.length_append,List.length_reverse,stack,train_size,show face.length=26 by rfl]
        unfold r;cases b <;> simp <;> omega)).mpr h
  have e := stationary (m:=m) (b:=b) (by omega) f ((v.tail (w:=n) (by omega)).trans d) l
  rw [v.advance _ _ (by unfold r;omega),Ruler.frame,
    show (↑r-(↑(r+n+716+984*j:Nat):Int)+↑(539+984*j : Nat))= -↑(n+177:Nat) by omega] at e
  exact e

end Field.Crystal

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
