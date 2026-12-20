import Rule30.BobbinLogicReturnRaceTimer

/-! A second alphabet makes the opposite choice under the same
five-sweep signal. Their concatenation selects arbitrary successor
words in either mode, including an intact outstanding timer. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Race.Dual
open Drift (Sends Wait flat)
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

def active : Digit → Tape
  | ⟨0,_⟩ => [3,3,1,1,1,2,2,2,1,1,1,1,2,2,2,2,1,1,1,1,0,3,1,2,3,3,1,1,1,3,3,1,1,1,0,1,1,1,4,1,0,0,0,0,2,2,2,3,1,2,1,1,0,0,0,0,2,2,0,0,0,0,2,2,2,2,0,2,0,0,2,2,3,3]
  | ⟨1,_⟩ => [3,3,1,1,1,2,2,2,1,1,1,1,2,2,2,0,0,0,0,2,1,1,1,0,0,0,0,2,1,1,3,3,1,3,3,1,1,1,4,1,1,1,1,2,4,3,1,1,2,2,2,2,0,0,0,0,1,2,2,2,2,0,2,2,1,2,2,1,1,3,3,3]
  | ⟨2,_⟩ => [3,3,1,1,1,2,2,2,1,1,1,1,2,2,2,0,0,0,0,2,1,2,2,2,2,0,2,1,1,1,2,2,2,2,0,2,1,0,0,0,2,1,2,2,2,1,1,1,1,2,2,2,2,0,0,0,3,3,4,3,4,3,4,1,4,3,1,3,3,3]
  | ⟨3,_⟩ => [3,3,1,1,1,2,2,2,1,1,1,1,2,2,2,0,0,0,0,2,1,2,2,2,2,0,2,1,1,1,2,2,2,3,3,1,3,3,1,2,2,2,2,3,1,1,1,1,0,0,0,0,1,2,1,2,2,2,0,2,2,1,2,2,1,1,3,3,3]
  | _ => [3,3,1,1,1,2,2,2,1,1,1,1,2,2,2,0,0,0,0,2,1,2,2,2,2,3,3,3,4,3,1,1,1,0,1,4,3,1,1,2,2,2,1,1,1,1,2,2,2,2,0,0,0,1,2,2,2,1,2,2,2,0,2,2,1,2,2,1,1,3,3,3]

theorem off (i : Digit) : Wait 5 (active i) [] := by
  apply Reel.sound
  decide +revert +kernel

theorem on (i : Digit) : Sends rightSignal (active i) rightSignal [i] := by
  apply Reel.sound
  decide +revert +kernel

def mix (u v : Tape) := u.flatMap right++v.flatMap active

theorem idle (u v : Tape) : Wait 5 (mix u v) u := by
  simpa only [List.append_nil] using
    (held rightHold u).join (erased (s:=flat 5) off v)

theorem fired (u v : Tape) : Sends rightSignal (mix u v) rightSignal v := by
  have g : Sends rightSignal (v.flatMap active) rightSignal v := by
    simpa using encode (u:=fun i => [i]) on v
  exact (erased rightErase u).join g

def pair (s u v : Tape) :=
  mix (Drift.deposit s.length u) (Drift.convert s s v)

theorem normal (s u v : Tape) : Wait (5+s.length) (pair s u v) u := by
  rw [Wait,Drift.flat.add]
  exact Sends.thenRun (idle _ _) (Drift.deposit_ok _ _)

theorem other (s u v : Tape) :
    Sends (rightSignal++s) (pair s u v) (rightSignal++s) v :=
  (fired ..).thenRun (Drift.realizes _ _ _ rfl)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Race.Dual
