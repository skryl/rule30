import Rule30.FlareLookoutSeed

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Lookout
open Center.Reverse (word short crop)
open Center (word_bit)
set_option Elab.async false

/-- The first 38 sites of this waiting example do recur. -/
def witness (i : Int) :=
  if i<107 then bit (38+i) else (0x12236d15e38a:Nat).testBit (i-107).toNat

theorem accepts : Ready witness := by
  apply ready.mpr
  constructor
  · intro i l
    rw [witness,if_pos (by omega),show 38+i=141+(i-103) by omega]
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem sharp : Still witness 96 38 ∧ run witness 11 145≠witness 145 := by
  have q : ∀ j : Fin 38, returns (word witness (96+↑j.val) 23)=true := by decide +kernel
  constructor
  · intro i l
    rw [show (96:Int)+11+i=96+↑i+11 by omega]
    exact (check _ _).mp (q ⟨i,l⟩)
  intro h
  have b : returns (word witness 134 23)=false := by decide +kernel
  have t := (check witness 134).mpr h
  rw [b] at t
  contradiction

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Lookout
