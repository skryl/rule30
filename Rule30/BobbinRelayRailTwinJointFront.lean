import Rule30.BobbinRelayRailTwinJointBoot

/-! Direct forward Rule 30 sweeps certify both possible front gains.
No inverse date or external comparison is used to advance the front. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Joint
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 24000

def image (a b : Bool) : Nat :=
  Repeat.manyBits (List.replicate 11 cold) (head a b) % 2^56 ||| (bits <<< 56)

theorem prefix_steps {x : Tape} {w l : Nat} (v : Window x 0 (l+2) w.testBit) (r : Nat) :
    Window (steps x r) 0 (l+2) (Repeat.manyBits (List.replicate r cold) w).testBit := by
  induction r with
  | zero => exact v
  | succ r ih =>
    rw [steps,List.replicate_succ,Repeat.manyBits]
    exact move ih

theorem full (a b : Bool) (s : Tape) : Window (reference a b s) 0 1917 (image a b).testBit := by
  have p := prefix_steps (l:=54) (first a b (stock s)) 11
  have h := (begin a b s).2.2.1
  intro i l
  rw [image,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
  by_cases e : i<56
  · simpa [e,show ¬56≤i by omega] using p i e
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
    simpa [e,show 56≤56+k by omega,Nat.add_sub_cancel_left,plate] using h k (by omega)

def record (a : Bool) := (train pulse [] (84+a.toNat)).reverse ++ [cold]

theorem checked (a b : Bool) : Live.fits 1915 (image a b) (record a)=true := by
  cases a <;> cases b <;> decide +kernel

theorem forward (a b : Bool) (s : Tape) : Ahead (reference a b s) 1917 (84+a.toNat) := by
  have f : Future (reference a b s) 1917 ((train pulse [] (84+a.toNat)).reverse ++ [cold]) :=
    Live.fits_ok (full a b s) (checked a b)
  obtain ⟨h,u⟩ := Live.split f
  have e : (train pulse [] (84+a.toNat)).length=15*(84+a.toNat) := by
    rw [train_len];rfl
  unfold At at h
  rw [e] at h u
  exact ⟨h,(future_cons.mp u).1⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Joint
