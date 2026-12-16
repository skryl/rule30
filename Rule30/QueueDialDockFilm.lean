import Rule30.QueueDialDualResult

/-! The literal eastern word at the first launch, on the unmodified
Solo trajectory. The four low bits are fixed by their real first visit,
not chosen separately from the two phases of the periodic guard. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dock
open Vote (Bits)
open Ruler (frame)

def contact (v : Bits) : Nat :=
  if v.a then
    if v.b then (if v.c then 0x6bedebdcba74d78796a else 0x6bedebdcba18f199957)
    else (if v.c then 0x6bedebdcba74d8524ad else 0x6bedebdcba18fe1966b)
  else
    if v.b then (if v.c then 0x6bedebdcba74d7b851a else 0x6bedebdcba18f1b8067)
    else (if v.c then 0x6bedebdcba74d86ae35 else 0x6bedebdcba18fe2cee0)

abbrev sample (z : Nat) (v : Bits) := Solo.sample z (Solo.date v%Solo.window)=contact v%16

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

theorem middle : ∀a b c:Bool,∀i:Fin 13,
    let v : Bits := ⟨a,b,c⟩
    Tall.inspect ((Solo.shift+Common.launch v)%Common.cycle) i.val=
      (contact v).testBit (4+i.val) := by
  decide +kernel

private theorem c0 : sample 0x6be71edf1afd6dba248 ⟨false,false,false⟩ := by
  decide +kernel

private theorem c1 : sample 0x6be4d16974dd513bd88 ⟨false,false,true⟩ := by
  decide +kernel

private theorem c2 : sample 0x6be71ec8a77517641e8 ⟨false,true,false⟩ := by
  decide +kernel

private theorem c3 : sample 0x6be4d17cba61ba36a48 ⟨false,true,true⟩ := by
  decide +kernel

private theorem c4 : sample 0x6be71edf48f38f1f438 ⟨true,false,false⟩ := by
  decide +kernel

private theorem c5 : sample 0x6be4d16900395fd9d38 ⟨true,false,true⟩ := by
  decide +kernel

private theorem c6 : sample 0x6be71ec8f94d0a5c1b8 ⟨true,true,false⟩ := by
  decide +kernel

private theorem c7 : sample 0x6be4d17cc02757e8a98 ⟨true,true,true⟩ := by
  decide +kernel

theorem checked (v : Bits) : sample (Solo.code v) v := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dock
