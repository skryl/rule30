import Rule30.TwoFeedbackFiveDwell

/-! At one fixed site in a moving 13-tick frame, the two special
13-bit words are absent in every more westerly position and phase.
Use packed masks to test one entire period at once. -/
namespace Rule30.Penta.Pitch.Wire.Pilot
open Rule30.Two.Feedback
open Recurrent Control Packet Plan.Packed Routing.Op
open Five.Dwell (profile)
set_option Elab.async false
set_option maxRecDepth 4096


def key (late : Bool) := if late then 2676 else 2557
def wait (late : Bool) := if late then 8 else 0

def window := join 1 782 (ring >>> 11456)
    (join 1 11545 ring 0x129879794fee7df7cd3)

theorem loaded : Has profile (-13200) 12400 window := by
  have a : Has profile (-13200) 782 (ring >>> 11456) := by
    intro i hi
    rw [Nat.testBit_shiftRight,profile,if_pos (by omega),ground,if_pos (by omega),
      show ((-13200+(i:Int)-92+272)%12238).toNat=11456+i by omega]
  have b : Has profile (-12418) 11545 ring := by
    intro i hi
    rw [profile,if_pos (by omega),ground,if_pos (by omega),
      show ((-12418+(i:Int)-92+272)%12238).toNat=i by omega]
  have c : Has profile (-873) 73 0x129879794fee7df7cd3 := by
    have h : ∀i : Fin 73,(0x129879794fee7df7cd3:Nat).testBit i.val=
        profile (-873+(i.val:Int)) := by decide +kernel
    intro i hi
    exact h ⟨i,hi⟩
  exact a.append (b.append c)

def matchAt (k x n : Nat) : Nat → Nat
  | 0 => 2^n-1
  | j+1 => (matchAt k x n j) &&& ((x >>> j) ^^^ (if k.testBit j then 0 else 2^n-1))

theorem seen {k x n i m : Nat} (hi : i<n)
    (h : ∀j,j<m → k.testBit j=x.testBit (j+i)) :
    (matchAt k x n m).testBit i=true := by
  induction m with
  | zero => rw [matchAt,Nat.testBit_two_pow_sub_one,decide_eq_true hi]
  | succ m ih =>
    rw [matchAt,Nat.testBit_and,ih (fun j l => h j (by omega)),Nat.testBit_xor,
      Nat.testBit_shiftRight,←h m (by omega)]
    cases k.testBit m <;> simp [Nat.testBit_two_pow_sub_one,hi]

def bound (late : Bool) (r : Nat) := 12358-r+if r<wait late then 1 else 0

set_option maxHeartbeats 800000 in
theorem clear (late : Bool) (r : Fin 13) :
    matchAt (key late) (evolve window r.val) (bound late r.val) 13 = 0 := by
  decide +revert +kernel

theorem center (late : Bool) :
    Has (run profile (wait late)) (-842) 13 (key late) := by
  have table : ∀ b : Bool,∀ i : Fin 13,
      (key b).testBit i.val=(evolve window (wait b)).testBit (12358-wait b+i.val) := by
    decide +kernel
  have e : wait late ≤ 8 := by cases late <;> decide
  have h := loaded.after (m:=12376) (wait late) (by omega)
  intro i l
  rw [table late ⟨i,l⟩,h _ (by dsimp;omega)]
  congr 1
  dsimp
  omega

theorem cleared (late : Bool) {r : Nat} (u : r<13) {j : Int}
    (lo : -13200+(r:Int)≤j) (l : j< -842 ∨ j= -842 ∧ r<wait late) :
    ¬Has (run profile r) j 13 (key late) := by
  intro y
  have h := loaded.after (m:=12376) r (by omega)
  let i := (j+13200-r).toNat
  have b : i<bound late r := by unfold i bound;split <;> omega
  have z := seen (k:=key late) (x:=evolve window r) (m:=13) b (by
    intro k g
    rw [y k g,h _ (by unfold i;omega)]
    congr 1
    unfold i
    omega)
  rw [clear late ⟨r,u⟩] at z
  simp at z

end Rule30.Penta.Pitch.Wire.Pilot
