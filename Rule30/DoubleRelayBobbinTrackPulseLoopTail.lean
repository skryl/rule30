import Rule30.DoubleRelayBobbinTrackPulseLoopColumns

namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Loop
open Plan
set_option Elab.async false

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem cycle : ∀b : Bool,columns b (frame b+period b)=columns b (frame b) := by
  decide +kernel

theorem periodPositive (b : Bool) : 0<period b := by cases b <;> decide

theorem tail (b : Bool) (i : Nat) :
    columns b (frame b+period b+i)=columns b (frame b+i) := by
  induction i with
  | zero => exact cycle b
  | succ i ih => rw [Nat.add_succ,Nat.add_succ,columns,columns,ih]

theorem repeats (b : Bool) (i t : Nat) :
    (plan b).west (frame b+i) t=(plan b).west (frame b+i%period b) t := by
  rw [←fields,←fields]
  have u (j n : Nat) : columns b (frame b+(period b*j+n))=columns b (frame b+n) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ,show frame b+(period b*j+period b+n)=frame b+period b+(period b*j+n)
          by omega,tail,ih]
  have e := u (i/period b) (i%period b)
  rw [Nat.div_add_mod] at e
  rw [field,field,e]

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Loop
