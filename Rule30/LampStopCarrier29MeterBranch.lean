import Rule30.LampStopCarrier29MeterShot

/-! The first changed trit controls the digit at a distance. This statement needs no future trit assumptions. -/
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

variable {x : Row} {n i j k m : Nat} {q b : Bool}

theorem Contact.packet (h : Contact x n i (2^j*k)) (e : j≤i) :
    Packet.Start x n (tap j) (decide (k%2=1)) (x (sink n j)) := by
  have a := separation j
  have p : tap j≤tap i := by
    rcases Nat.eq_or_lt_of_le e with z|lt
    · rw [z];exact Nat.le_refl _
    exact Nat.le_of_lt (meter.increasing lt)
  have s := upper j k
  have f := h.1 0 (by decide)
  have g := h.1 1 (by decide)
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin] at f
  rw [Quad.Pulse.Beat.Toggle.trit] at g
  change Growth.triple _ _=hot at f
  change Growth.triple _ _=warm at g
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · cases r : x (1-↑n) <;> cases l : x (2-↑n) <;> rw [r,l] at f <;> first | rfl | contradiction
  · cases r : frame x 1 (1-↑n) <;> cases l : frame x 1 (2-↑n) <;>
      rw [r,l] at g <;> first | rfl | contradiction
  · exact (h.2 _ (by omega)).trans (s.1 _ (by omega))
  · intro z r l
    rw [h.2 z (by omega),s.1 z l,seed,decide_eq_false (by omega)]
  · rw [h.2 _ (by omega),s.2,seed,decide_eq_false (by omega),Bool.false_xor]
  · rw [strip,sink,Nat.add_assoc]

theorem Contact.signal (h : Contact x n i (2^j*k)) (e : j≤i) :
    frame x 1 (-↑n)=false ∧
    ∀r,Packet.select x n false r=(if r= -↑n then true else frame x 1 r) :=
  ⟨(h.packet e).zero,fun _ => rfl⟩

theorem Contact.even (h : Contact x n i (2^j*k)) (e : j≤i) (l : tap j=6+2*m) :
    frame x (m+5) (sink n j)=
       (x (sink n j) ^^ decide (m%2=0) ^^ (!decide (k%2=1))) ∧
    frame (Packet.select x n false) (m+4) (sink n j)=
       (x (sink n j) ^^ decide (m%2=0)) := by
  have s := h.packet e
  have u := s.full
  rw [l] at s
  have a := s.write true
  have b := s.write false
  rw [u,←Ruler.add,show 1+(m+4)=m+5 by omega,strip,Bool.true_and] at a
  rw [strip,Bool.false_and,Bool.xor_false] at b
  rw [show -↑(n+(7+2*m):Nat)=sink n j by unfold sink;omega] at a b
  exact ⟨a,b⟩

theorem Contact.odd (h : Contact x n i (2^j*k)) (e : j≤i) (l : tap j=5+2*m) :
    frame x (m+4) (sink n j+1)=
       (!(decide (k%2=1) ^^ decide (m%2=1))) ∧
    frame (Packet.select x n false) (m+3) (sink n j+1)=
       (decide (k%2=1) ^^ decide (m%2=1)) := by
  have s := h.packet e
  have u := s.full
  rw [l] at s
  have a := s.toggle true
  have b := s.toggle false
  rw [u,←Ruler.add,show 1+(m+3)=m+4 by omega,strip,Bool.xor_true] at a
  rw [strip,Bool.xor_false] at b
  rw [show -↑(n+(5+2*m):Nat)=sink n j+1 by unfold sink;omega] at a b
  exact ⟨a,b⟩

end Rule30.LampStop.Carrier29.Meter
