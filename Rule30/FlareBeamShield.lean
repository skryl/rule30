import Rule30.FlareBeam

/-! The stationary shield remains closed for arbitrary inputs to its east. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beam
open Center (word_bit)
open Center.Reverse (short crop)
open Center.Reverse renaming word → wrd
open DoubleRelay.Bobbin.Track
set_option Elab.async false
variable {x y : Row} {t u n m i j k r : Nat} {a : Int} {b : Bool}

set_option maxHeartbeats 2000000 in
private theorem transitions : ∀ t : Fin 11,
    Fixed 9 (18+39*↑t.val) (shield t.val) (shield ((t.val+1)%11)) := by
  decide +kernel

theorem Lock.keep (h : Lock x a i) (l : i<11) (t : Nat) :
    Lock (run x t) a ((i+t)%11) := by
  induction t with
  | zero => simpa [run,Nat.mod_eq_of_lt l] using h
  | succ t ih =>
    have g := Band.next ih (fixed (by decide) (transitions ⟨(i+t)%11,by omega⟩))
    dsimp only at g
    rw [show back false=0 from rfl,Int.sub_zero,Int.sub_zero,
      show ((i+t)%11+1)%11=(i+(t+1))%11 by omega] at g
    apply g.phase
    omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beam
