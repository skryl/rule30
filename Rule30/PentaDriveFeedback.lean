import Rule30.PentaDriveWire

namespace Rule30.Penta.Drive
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Live Held packet act eval compose)
open Print (stepBy pulse)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {u v w : List Bool} {s r a : Digit} {b : Bool}

theorem altered {ps : Dense.Steps} (h : Live x (b::v) y s)
    (p : valid b s ps=true) : Live (alternate x) v y (other b s) := by
  match ps with
  | [] => contradiction
  | [_] => contradiction
  | (m,a)::(n,d)::qs =>
    simp only [valid,Bool.and_eq_true,beq_iff_eq] at p
    obtain ⟨⟨⟨⟨p1,p2⟩,p3⟩,p4⟩,p5⟩ := p
    obtain ⟨data,west⟩ := contact h
    have f := Stride.sound data p2
    rw [p1] at f
    have z := Recurrent.changed f 10
    have g : Has (switch x) (-11) m (swapped b s) := z
    have k := Stride.sound g p4
    rw [p3] at k
    have c : Has (resume x) 0 n (evolve (swapped b s) 5) := by
      intro i l
      rw [k i l,resume]
      congr 1 <;> omega
    exact Five.run_all (qs:=tail) (ps:=qs) (by decide +kernel) west c p5

theorem feedback (h : Live x (b::v) y s) :
    Live (alternate x) v y (other b s) := altered h (checked b s)


end Rule30.Penta.Drive
