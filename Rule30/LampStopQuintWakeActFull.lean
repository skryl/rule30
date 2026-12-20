import Rule30.LampStopQuintWakeActFullCheck
import Rule30.LampStopQuintWakeActRun

/-!
The same literal inputs and a full-width preparation yield the
indefinitely repeating four-phase register, retaining the first input
and the command's answer on every fourth visit.
-/
namespace Rule30.LampStop.Quint.Wake
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Act.Full

theorem fire {x : Row} {j : Int} {g : Op} {b c : Bool} (h : Patch x j 1100 (data g b c)) :
    Live (run x 6840) (j-2280) b (out g b c) := by
  have u := h.travel (table g b c)
  rw [show 90*76=6840 by rfl,show (30:Int)*↑(76:Nat)=2280 by rfl] at u
  exact u

theorem literals (m : Nat) (g : Op) (b c : Bool) :
    let x := load m g b c
    x (60*m+9)=b ∧ x (60*m+20)=c ∧
    ∀r, r≠60*m+9 → r≠60*m+20 → x r=load m g false false r := by
  have a := installed m g b c
  refine ⟨(a.2 9 (by decide)).trans (pins g b c).1,
    (a.2 20 (by decide)).trans (pins g b c).2,?_⟩
  intro r l q
  unfold load
  split
  · rw [rest _ _ _ _ (by omega) (by omega)]
  rfl

end Act.Full

private theorem reload_table :
    ∀i : Index,lo i=true → accepts ⟨size true i,word true i,false⟩
      252 (Act.data 5 true false)=true := by decide +kernel

/-- A restricted unedited return. The very same short actuator
    reappears with its two inputs fixed on odd phases of the high rail. -/
theorem Live.reload {x : Row} {j : Int} {i : Index}
    (h : Live x j true i) (a : lo i=true) :
    Patch x j 252 (Act.data 5 true false) :=
  Patch.reduce h (reload_table i a)

end Rule30.LampStop.Quint.Wake
