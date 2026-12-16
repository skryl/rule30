import Rule30.CouplerCellResult
import Rule30.Packet

/-! Replay literal initial pins through arbitrarily many successful
reloads. Each check elides the already proved periodic west. -/
namespace Rule30.Coupler.Wicket.Cell
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)

set_option exponentiation.threshold 140000

variable {x : Row} {a i : Int} {k t : Nat}
open Packet (Has evolve)
open Plan.Packed (join)

variable {m v r code : Nat}

def slide (v t : Nat) := evolve (join 1 22 0x310b5b v) t >>> (22-t)

theorem slideWord (b : Base x a 2) (l : t≤22)
    (e : word x a (t+r)=v%2^(t+r)) :
    word (run x t) a r=slide v t%2^r := by
  have f : Has x (a-22) 22 0x310b5b := by
    have z : ∀j : Fin 22,(0x310b5b:Nat).testBit j.val=bit (-20+↑j.val) := by decide +kernel
    intro j c
    rw [z ⟨j,c⟩,b _ (by omega)];dsimp only;congr 1;omega
  have g : Has x (a-22+↑(22:Nat)) (t+r) v := by
    intro j c
    have z := word_bit x a c
    rw [e,Nat.testBit_mod_two_pow,decide_eq_true c,Bool.true_and] at z
    rw [show a-22+↑(22:Nat)=a by omega,z]
  have d := (f.append g).after (m:=22-t+r) t (by omega)
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow]
  by_cases u : j<r
  · rw [word_bit _ _ u,decide_eq_true u,Bool.true_and,slide,Nat.testBit_shiftRight,d _ (by omega)]
    congr 1;omega
  rw [decide_eq_false u,Bool.false_and,Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (short ..) (Nat.pow_le_pow_right (by decide) (by omega)))]

def test (v t r code : Nat) : Nat → Bool
  | 0 => slide v t%2^r==code
  | j+1 => !v.testBit 10 && test (slide v 22) t r code j

theorem replay (h : Loaded x a) (l : t≤22)
    (e : word x a (22*k+t+r)=v%2^(22*k+t+r)) (d : test v t r code k=true) :
    Sleep x a k ∧ word (run x (22*k+t)) a r=code := by
  induction k generalizing v x with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add] at e ⊢
    exact ⟨fun _ q => False.elim (by omega),(slideWord h.1 l e).trans (beq_iff_eq.mp d)⟩
  | succ k ih =>
    rw [test,Bool.and_eq_true,Bool.not_eq_true'] at d
    have g := word_bit x a (show 10<22*(k+1)+t+r by omega)
    rw [e,Nat.testBit_mod_two_pow,decide_eq_true (by omega : 10<22*(k+1)+t+r),
      Bool.true_and,d.1] at g
    have y := (reload h g.symm).2
    rw [show 22*(k+1)+t+r=22+(22*k+t+r) by omega] at e
    obtain ⟨w,f⟩ := ih y (slideWord h.1 (by decide : 22≤22) e) d.2
    refine ⟨?_,?_⟩
    · intro j b
      cases j with
      | zero => exact g.symm
      | succ j =>
        rw [show 22*(j+1)=22+22*j by omega,run_add]
        exact w j (by omega)
    rw [show 22*(k+1)+t=22+(22*k+t) by omega,run_add]
    exact f

end Rule30.Coupler.Wicket.Cell
