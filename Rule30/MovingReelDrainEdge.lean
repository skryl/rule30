import Rule30.CompassQueueFlareResendDrainResult
import Rule30.MovingReelFiniteSwitch

/-! A common lower row handles alternatives with matching two-cell histories. -/
namespace Rule30.MovingReel
namespace Drain
open Rotor.Front.Pair.Compass
open Queue.Flare
open Queue.Fast (Clock Top)
open Watched.Control.Motion.Vault hiding frame
open Ruler (frame)

open Watched.Control.Motion.Vault.Ray (hop walk)

def shared : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | n+1,a,b => (a%4==b%4) && shared n (Ray.hop a) (Ray.hop b)

theorem shared.prefix {x y : Row} {i : Int} {a b n : Nat}
    (hx : Top x i a) (hy : Top y i b) (h : shared n a b=true)
    (l : ∀ j<i,y j=x j) :
    ∀j<i,frame y n j=frame x n j := by
  induction n generalizing x y a b with
  | zero => rw [Ruler.origin,Ruler.origin];exact l
  | succ n ih =>
    rw [shared,Bool.and_eq_true,beq_iff_eq] at h
    rw [Nat.add_comm,Ruler.add,Ruler.add]
    apply ih (hx.run 1) (hy.run 1) h.2
    have u (j : Int) (r : j≤i+1) : y j=x j := by
      by_cases q : j<i
      · exact l j q
      let k := (j-i).toNat
      have f : k<2 := by unfold k;omega
      have g := congrArg (fun z : Nat => z.testBit k) h.1
      dsimp only at g
      rw [show 4=2^2 by decide,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,
        decide_eq_true f,Bool.true_and,Bool.true_and] at g
      rw [show j=i+↑k by unfold k;omega,hx,hy,g]
    intro j r
    simp only [frame,run,Rule30.step]
    simp only [run,u _ (show j+↑(1:Nat)-1≤i+1 by omega),
      u _ (show j+↑(1:Nat)≤i+1 by omega),u _ (show j+↑(1:Nat)+1≤i+1 by omega)]

theorem shared.edited {x : Row} {i : Int} {a : Nat} (h : Top x i a) (j : Nat) :
    Top (Retry.toggle x (i+↑j)) i (a ^^^ 2^j) := by
  intro k
  rw [Retry.toggle,h,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases q : k=j
  · subst k;simp
  simp [q,Ne.symm q];omega

theorem shared.at {x : Row} {i : Int} {a : Nat} (h : Top x i a) (t : Nat) :
    frame x t i=(walk a t).testBit 0 := by simpa only [Int.natCast_zero,Int.add_zero] using h.run t 0

end Drain
end Rule30.MovingReel
