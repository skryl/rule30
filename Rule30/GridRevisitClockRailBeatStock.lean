import Rule30.GridRevisitClockRailBeat
import Rule30.LampStopQuintDigitDown

/-!
A periodic 60-site field supplies indefinitely many decrements.
One 12-ray section costs exactly twelve ordinary ticks, so the tap
stays at one physical site. Neither the count nor the marker enters
the field.
-/
namespace Rule30.Grid.Revisit.ClockRail.Beat
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open LampStop.Quint
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8200

variable {x : Tape} {n i k t : Nat} {r : Digit.D} {b : Bool}

def bits : Nat := 0xc2a2e3c185261df
def stock := Stage.periodic 60 bits.testBit
def rest := (bits >>> 12) ||| ((bits%4096) <<< 48)

theorem repeats : stock=Rec.concat bits.testBit 60 stock :=
  (Stage.fixed (l:=60) bits.testBit 1).symm

theorem shifted : drop stock 12=Stage.periodic 60 rest.testBit := by
  have e : ∀j : Fin 60,bits.testBit ((12+j.val)%60)=rest.testBit j.val := by decide +kernel
  funext j
  rw [drop,stock,Stage.periodic,Stage.periodic,show (12+j)%60=(12+j%60)%60 by omega]
  exact e ⟨j%60,by omega⟩

theorem inverse : Repeat.unscan (pulse.take 12) stock=drop stock 12 := by
  have e : walk (pulse.take 12) bits.testBit 60=pulse.take 12 := by decide +kernel
  have z : ∀j : Fin 60,(Repeat.manyBits (pulse.take 12) rest).testBit j.val=
      bits.testBit j.val := by decide +kernel
  have y : ∀j<60,bits.testBit j=fillTrace (pulse.take 12) rest.testBit j := by
    intro j h;rw [Repeat.many_ok];exact (z ⟨j,h⟩).symm
  rw [shifted]
  have r : Stage.periodic 60 rest.testBit=Rec.concat rest.testBit 60
      (Stage.periodic 60 rest.testBit) := (Stage.fixed (l:=60) rest.testBit 1).symm
  funext j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rw [repeats,r,Guard.Stable.unpack e,Rec.concat,Rec.concat]
    split
    · have u := Zero.Cycle.undo y (pulse.take 12) j (by assumption)
      rw [Repeat.unpacked] at u;exact u
    exact ih _ (by omega)

theorem supply : stock=Digit.slot stock := by
  have e : ∀j : Fin 12,bits.testBit j.val=Digit.word.testBit j.val := by decide +kernel
  funext j
  rw [Digit.slot,inverse,Rec.concat]
  split
  · rename_i h
    rw [stock,Stage.periodic,Nat.mod_eq_of_lt (by omega)]
    exact e ⟨j,h⟩
  rw [drop,show 12+(j-12)=j by omega]

theorem stable : Repeat.unscan pulse stock=stock := by
  have e : Steady pulse pulse bits 60 := by apply steady <;> decide +kernel
  funext j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rw [repeats,Guard.Stable.preserve e,Rec.concat,Rec.concat]
    split
    · rfl
    exact ih _ (by omega)

end Rule30.Grid.Revisit.ClockRail.Beat
