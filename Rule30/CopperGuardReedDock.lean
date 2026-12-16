import Rule30.CopperGuardReedHead

/-! The western preparation uses only two raw histories strictly
before the contact. No bit of the source at the appointment is used
to choose this plate. -/
namespace Rule30.Copper.GuardReed
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1300000

open Quick.Seven.Library.Steer.Back (repair restore)

def template (A : Int) : Row := fun i =>
  if i<A-7 then bit (119+(i-(A-7))) else (8:Nat).testBit (i-(A-7)).toNat

def install (x : Row) (T : Nat) (A : Int) : Row :=
  fun i => if i<A-↑T then DoubleRelay.Bobbin.Track.Quiet.Dock.west T
    (Beam.past x T A) (A-1) (template A) i else x i

variable (x : Row) (T : Nat) (A : Int)

theorem preserve (u : Nat) (i : Int) (l : A-↑T+↑u≤i) :
    run (install x T A) u i=run x u i := by
  apply light_cone
  intro j v _
  rw [install,if_neg (by omega)]

theorem reached (i : Int) (l : i<A) : run (install x T A) T i=template A i := by
  let z : Row := fun j => if j<A then template A j else run x T j
  have p : ∀j>A-1,z j=run x T j := fun _ u => if_neg (by omega)
  obtain ⟨f,g⟩ := restore p
  have q : install x T A=repair x T (A-1) z := by
    funext j
    rw [install]
    split
    next v =>
      apply DoubleRelay.Bobbin.Track.Quiet.Dock.solve
      · intro k u
        rw [f]
        exact (show z k=template A k from if_pos (by omega)).symm
      · intro s
        dsimp only [Beam.past]
        rw [show A-1+1=A by omega]
        exact Prod.ext (g s.val (by omega) (A-↑T+↑s.val) (by omega)).symm
          (g s.val (by omega) (A-↑T+↑s.val+1) (by omega)).symm
      omega
    next v => exact (g 0 (by omega) _ (by omega)).symm
  rw [q,f]
  exact if_pos l

theorem connected : Head (run (install x T A) T) A := by
  constructor
  · intro i l
    rw [reached _ _ _ _ (by omega),template,if_pos l]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases z : i<7
  · rw [word_bit _ _ z,reached _ _ _ _ (by omega),template,if_neg (by omega),
      show (A-7+↑i-(A-7)).toNat=i by omega]
  have r := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt z)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) r),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 8<2^7) r)]

theorem raw : run (install x T A) T A=run x T A :=
  preserve x T A T A (by omega)

end Rule30.Copper.GuardReed
