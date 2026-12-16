import Rule30.QueueDialSoloCheck

/-! Independent exact cyclic checks for the eight installed rays.
Each computation uses expanded bits only to the local column period.
The checks are deliberately done serially. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Solo
open Vote (Bits)

def code (v : Bits) : Nat :=
  if v.a then
    if v.b then (if v.c then 0x6be4d17cc02757e8a98 else 0x6be71ec8f94d0a5c1b8)
    else (if v.c then 0x6be4d16900395fd9d38 else 0x6be71edf48f38f1f438)
  else
    if v.b then (if v.c then 0x6be4d17cba61ba36a48 else 0x6be71ec8a77517641e8)
    else (if v.c then 0x6be4d16974dd513bd88 else 0x6be71edf1afd6dba248)

def filtered (v : Bits) (t : Nat) :=
  (List.range 13).all fun j => Tall.inspect t j==(upperKey v).testBit j

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

theorem encoded (v : Bits) : raw v=code v := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem calibration :
    (∀i:Fin 71,Tall.inspect shift i.val=initial.testBit i.val) ∧
    (∀a b c d:Bool,∀i:Fin 16,
      filtered ⟨a,b,c⟩ (Tall.carry ⟨d,b,c⟩ i.val)=
      (Tall.carry ⟨d,b,c⟩ i.val==(shift+Common.launch ⟨a,b,c⟩)%Common.cycle)) := by
  decide +kernel

private theorem c0 : good 0x6be71edf1afd6dba248 ⟨false,false,false⟩=true := by
  decide +kernel

private theorem c1 : good 0x6be4d16974dd513bd88 ⟨false,false,true⟩=true := by
  decide +kernel

private theorem c2 : good 0x6be71ec8a77517641e8 ⟨false,true,false⟩=true := by
  decide +kernel

private theorem c3 : good 0x6be4d17cba61ba36a48 ⟨false,true,true⟩=true := by
  decide +kernel

private theorem c4 : good 0x6be71edf48f38f1f438 ⟨true,false,false⟩=true := by
  decide +kernel

private theorem c5 : good 0x6be4d16900395fd9d38 ⟨true,false,true⟩=true := by
  decide +kernel

private theorem c6 : good 0x6be71ec8f94d0a5c1b8 ⟨true,true,false⟩=true := by
  decide +kernel

private theorem c7 : good 0x6be4d17cc02757e8a98 ⟨true,true,true⟩=true := by
  decide +kernel

theorem checked (v : Bits) : good (code v) v=true := by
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

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Solo
