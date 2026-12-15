import Rule30.TwoFeedbackQuadGuard

/-!
Surplus high symbols force a nonzero level. The last command maps
exactly level zero to phase 4. Two more clock turns modulo eight
select the original wall detector's accepting packet.
-/
namespace Rule30.Two.Feedback.Quad
open Recurrent Recurrent.Line Wall Routing.Op Packet Plan.Packed Stride

def finalPhase (z : Bool) (l : Level) : Phase := if z && (l != 0) then 0 else 4

private def sourceBits (z : Bool) (l : Level) :=
  join 1 19 (opcode (z,false)) (word (phase l))

private def length (l : Level) := [105,102,103,104][l.val]!
private def steps (z : Bool) (l : Level) := Stride.parse [
    "11333333333333331333331333333333333313333333333333333333333333333133333333333131333331333333333133311333333333333333331333333333333333333133333313333333333333333333333131133333333331333331333",
    "3333333333333333333313333331333313333331333333331333331333333133333333331333333333333333333333333333133333333333333333133333333313311333333333333333333333331333333333333333333333333333333",
    "333333333333333333333333333333333333313333333333333333333133333313333333333333333333333333333333333333333333333133333333333333333331333313333333333333333333333313333333313333333333333",
    "3333331313333333333333333333333333333333333333333333133133333333333333333333333333313333333131333331333333333313333333133333333331333333333333333333313333333333333333333333331333333333313",
    "113333333333333313333333333333333333333333333333313333333333313333333333333333333133333333333333331333333333133333333333333313333331333333333333331333311333333333333331313333133333333331333",
    "33331333333333333333313333333333333333333333333333333333311333313333333333333333333333333333333333331333333333333333333333313333333333333331333333333333333331333333333333113333333333333",
    "333333313133333333333333333333331313313333333333333333333333333333333333313333331133333333313313333331333333333333333333133333333333333331333333333333133313133333333333313333333333333333333",
    "333333131333333333333333333333333331333331333333333333333333333333133333333333131333333333333333331333333333133331333333331333333333333333333133333333331331333313333333333333333331313333333"][4*z.toNat+l.val]!

private theorem first (z : Bool) (l : Level) :
    checkSteps (evolve (sourceBits z l) 13) (length l) 121 (sourceBits z l)
      (Stride.parse "13333")=true := by decide +revert +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
private theorem valid (z : Bool) (l : Level) :
    prepared 41 (length l) (evolve (sourceBits z l) 13) (finalPhase z l) (steps z l)=true := by
  decide +revert +kernel

theorem finish_step {r y : Row} {z : Bool} {l : Level}
    (a : At r (Quad.control (z,false) y) (phase l)) :
    At (frame r 42) y (finalPhase z l) := by
  have u : LeftEq r ((op (z,false)).load (Line.clock 41 y)) := a.base
  obtain ⟨p,h⟩ := readied (op_safe (z,false)) u
  have b : Has r (-19) 19 (opcode (z,false)) := p
  have f := sound (b.append a.data) (first z l)
  have v : Has (frame r 1) 0 (length l) (evolve (sourceBits z l) 13) := by
    intro i hi
    rw [f _ hi,frame,show elapsed (Stride.parse "13333")=13 by decide]
    congr 1
    omega
  have g : LeftEq (frame r 1) (Line.clock 41 y) := by
    intro i hi
    have e := h i hi
    change run r 13 (i+13-19)=_ at e
    rw [show i+13-19=i-6 by omega] at e
    exact e
  rw [show (42:Nat)=1+41 by rfl,frame_add]
  exact load_segment g v (by decide) (valid z l)

theorem end_alarm {r : Row} {d : Nat} {l : Level}
    (a : At r (Line.clock d stripe) (finalPhase true l)) (q : d%8=2) (t : Nat) :
    detector.fires (run (place r d) t) ↔ t=13*d+4 ∧ l=0 := by
  by_cases e : t<13*d
  · exact iff_of_false (aligned a.base e) (by omega)
  have g : run (place r d) (13*d)=frame r d := by
    funext i
    unfold place frame
    rw [translate]
  have v := a.skip
  have u : Recurrent.advance (finalPhase true l) d=packet (decide (l≠0)) := by
    apply Fin.ext
    by_cases h : l=0
    · subst l
      change (4+d)%8=6
      omega
    simp only [finalPhase,bne_iff_ne.mpr h,Bool.and_true,if_true,decide_eq_true h]
    change (0+d)%8=2
    omega
  rw [u] at v
  rw [show t=13*d+(t-13*d) by omega,run_add,g,exact_time v]
  exact and_congr (by omega) (by simp)

end Rule30.Two.Feedback.Quad
