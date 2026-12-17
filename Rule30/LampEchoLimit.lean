import Rule30.LampEchoBand

/-!
A limitation shared by all these receivers. A suffix remains physically
recoverable on the moving eastern half-line, but it cannot influence the
two fixed readouts until well after the station starts.
-/
namespace Rule30.Quick.LampEcho

set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 9000

variable {x y k : Nat}

theorem words (i : Nat) (h : Agree x y (k+8*i)) :
    Agree (word x i) (word y i) k := by
  induction i generalizing k with
  | zero => exact h
  | succ i ih =>
    rw [word,word]
    rw [show k+8*(i+1)=k+8+8*i by omega] at h
    exact (ih h).sweep

variable (n : Nat) (g : Fin 16) (a b : Bool) (u v : Nat)

theorem sameLow (t : Nat) (l : t≤5223+83*n) :
    LampRelay.literal.fires (run (LampRelay.input n g a b u) t) ↔
    LampRelay.literal.fires (run (LampRelay.input n g a b v) t) := by
  rw [LampRelay.low,LampRelay.low]
  apply and_congr_right
  intro _
  refine exists_congr fun i => and_congr_right fun z => ?_
  have h := independent n g a b u v
  have e := words i (k:=5) (h.smaller (by unfold LampRelay.launch Seven.Jump.time at z;omega))
  unfold LampNand.transferOf transfer enable augend addend
  rw [e 0 (by decide),e 2 (by decide),e 3 (by decide),e 4 (by decide)]

theorem sameHigh (t : Nat) (l : t≤5216+83*n) :
    LampRelay.alarm (run (LampRelay.input n g a b u) t) ↔
    LampRelay.alarm (run (LampRelay.input n g a b v) t) := by
  rw [LampRelay.reports,LampRelay.reports]
  apply and_congr_right
  intro _
  refine exists_congr fun i => and_congr_right fun z => ?_
  have h := independent n g a b u v
  have e := words i (k:=12) (h.smaller (by unfold LampRelay.launch Seven.Jump.time at z;omega))
  rw [LampRenew.enough e]

end Rule30.Quick.LampEcho
