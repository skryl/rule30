import Rule30.LampStopBorrowToggleCode
import Rule30.LampStopBorrowToggleVerify

namespace Rule30.LampStop.Borrow.Toggle
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000

private theorem v000 : (pulse false false 0).Valid :=
  Verify.valid (m:=5) (by decide +kernel)

private theorem v001 : (pulse false false 1).Valid :=
  Verify.valid (m:=4) (by decide +kernel)

private theorem v002 : (pulse false false 2).Valid :=
  Verify.valid (m:=3) (by decide +kernel)

private theorem v003 : (pulse false false 3).Valid :=
  Verify.valid (m:=3) (by decide +kernel)

private theorem v010 : (pulse false true 0).Valid :=
  Verify.valid (m:=6) (by decide +kernel)

private theorem v011 : (pulse false true 1).Valid :=
  Verify.valid (m:=4) (by decide +kernel)

private theorem v012 : (pulse false true 2).Valid :=
  Verify.valid (m:=4) (by decide +kernel)

private theorem v013 : (pulse false true 3).Valid :=
  Verify.valid (m:=4) (by decide +kernel)

private theorem v100 : (pulse true false 0).Valid :=
  Verify.valid (m:=5) (by decide +kernel)

private theorem v101 : (pulse true false 1).Valid :=
  Verify.valid (m:=4) (by decide +kernel)

private theorem v102 : (pulse true false 2).Valid :=
  Verify.valid (m:=5) (by decide +kernel)

private theorem v103 : (pulse true false 3).Valid :=
  Verify.valid (m:=4) (by decide +kernel)

private theorem v110 : (pulse true true 0).Valid :=
  Verify.valid (m:=6) (by decide +kernel)

private theorem v111 : (pulse true true 1).Valid :=
  Verify.valid (m:=5) (by decide +kernel)

private theorem v112 : (pulse true true 2).Valid :=
  Verify.valid (m:=4) (by decide +kernel)

private theorem v113 : (pulse true true 3).Valid :=
  Verify.valid (m:=3) (by decide +kernel)

theorem valid (op s : Bool) (i : Fin 4) : (pulse op s i).Valid := by
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  cases op <;> cases s <;> rcases e with rfl|rfl|rfl|rfl
  · exact v000
  · exact v001
  · exact v002
  · exact v003
  · exact v010
  · exact v011
  · exact v012
  · exact v013
  · exact v100
  · exact v101
  · exact v102
  · exact v103
  · exact v110
  · exact v111
  · exact v112
  · exact v113

end Rule30.LampStop.Borrow.Toggle
