import Rule30.PentaNeedleDual

/-! A full verdict on both installations, with the one-cell
intervention at the earlier moving contact. -/
namespace Rule30.Penta.Needle.Dual
open Rotor.Front.Pair.Compass.Queue.Flare
open Pin.Passage (Verdict movie)
set_option Elab.async false
variable {x : Bool → Row} {t d : Nat} {a : Int}

theorem response (h : Ready x t d a) (b : Bool) :
    let y := Inverter.connect (x b) (t+d) a
    let j := Inverter.place (t+d)+↑d
    Verdict (fun v => run y v 2) (!b) (Inverter.due (t+d)) ∧
    Verdict (movie y t j) b (Inverter.due (t+d)) := by
  let y := Inverter.connect (x b) (t+d) a
  let j := Inverter.place (t+d)+↑d
  have f : j-↑(d+1:Nat)=Pin.place (t+d+1) := by unfold j Inverter.place;omega
  have g : Pin.Port (run y (t+(d+1))) (j-↑(d+1:Nat)) := by
    rw [←Nat.add_assoc,f]
    exact Pin.cover (Pin.install (x b) (t+d) a) (t+d+1) (a-1)
  have w : Pin.Fits (t+(d+1)) (j-↑(d+1:Nat)) := by
    rw [←Nat.add_assoc,f]
    exact Pin.ready _
  have z : run y (t+(d+1)) (j-↑(d+1:Nat))=(!b) := by
    rw [←Nat.add_assoc,show j-↑(d+1:Nat)=Inverter.place (t+d)-1 by unfold j;omega]
    exact (Inverter.physical ..).trans (congrArg (!·) (h.result b))
  have normal := Pin.Passage.record g w
  have edited := Pin.Passage.toggle g w (openPath h b)
  rw [z,f,←Nat.add_assoc] at normal
  rw [z,Bool.not_not,f,←Nat.add_assoc] at edited
  exact ⟨normal,edited⟩

end Rule30.Penta.Needle.Dual
