import Rule30.TrackStripeRay

namespace Rule30.TrackStripe
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackNative (Impact Corridor hit delay rank)

variable {u : Word} (h : u≠[])

include h in
theorem scan (a : Nat) (w : 0<a) : EndAt u a (depth u (level a)) := by
  cases r : level a with
  | zero =>
    obtain ⟨m,y⟩ := TrackNeedle.odd a w
    rw [r,Nat.pow_zero,Nat.one_mul] at y
    rw [depth]
    refine ⟨Nat.zero_le _,?_,by intro i _ v;omega⟩
    change raw u a 0=false
    rw [raw,show delay 0=0 by rfl,Nat.add_zero,Int.natCast_zero,Int.sub_zero,
      Int.add_zero,(oscillator h a).2.2]
    exact decide_eq_false (by omega)
  | succ j =>
    have g := mark u w r
    refine ⟨Nat.zero_le _,?_,?_⟩
    · have y := (g.after (delay (depth u (j+1)))).1
      rw [high u _] at y
      change raw u a (depth u (j+1))=false
      rw [shiftedBit];exact Bool.eq_false_iff.mpr y
    intro i _ p v
    rw [shiftedBit,(g.after _).2 _ (by omega),high u i] at v
    cases v

theorem cutoff (u : Word) (a : Nat) (w : 0<a) : delay (depth u (level a))≤a := by
  have z := TrackSeed.boundAge w
  cases r : level a with
  | zero => rw [depth];exact Nat.zero_le _
  | succ j =>
    rw [r,Nat.pow_succ] at z
    have := near u j;unfold delay;omega

theorem distance (u : Word) (a d : Nat) (w : delay d≤a) :
    edge u≤origin u a-↑(delay d) ∧
    a+delay d+((origin u a-↑(delay d))-edge u).toNat=2*a := by
  unfold origin;omega

end Rule30.TrackStripe
