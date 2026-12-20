import Rule30.LampStopBorrowToggleContactGuard

/-!
A finite region west of a pair of periodic rays is restored exactly
at a common stride, including the final poll when the pair changes.
The initial contents of that entire region are unrestricted.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Stride
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000

def Active (x : Row) (j : Int) (L : Nat) :=
  ∀i,j≤i → i<j+2 → ∀t,t+96<L → frame x (t+96) i=frame x t i

variable {x : Row} {j i : Int} {L t N k : Nat}

theorem Active.period (h : Active x j L) (N : Nat) (r : j-↑N≤i)
    (u : i<j+2) (l : t+96*2^N≤L) (b : t+96*2^N=L → i<j) :
    frame x (t+96*2^N) i=frame x t i := by
  induction N generalizing t i with
  | zero => exact h i (by omega) u t (by omega)
  | succ N ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two] at l b ⊢
    let P := 96*2^N
    by_cases z : j≤i
    · rw [←Nat.add_assoc,ih (by omega) u (by omega) (by omega),
        ih (by omega) u (by omega) (by omega)]
    have a : ∀k,k<t+P → frame x (k+P) (i+1)=frame x k (i+1) ∧
        frame x (k+P) (i+2)=frame x k (i+2) := by
      intro m g
      have f : m+96*2^N<L := by unfold P at g;omega
      exact ⟨ih (by omega) (by omega) (by omega) (by omega),
        ih (by omega) (by omega) (by omega) (by omega)⟩
    have q := (xorReturn a).trans (xorReturn (t:=t) (fun r v => a r (by omega))).symm
    rw [←Nat.add_assoc]
    exact (show ∀r s b : Bool,(r ^^ s)=(s ^^ b) → r=b by decide) _ _ _ q

theorem Active.window (h : Active x j L) (N k : Nat) (l : 96*2^N*k≤L) :
    Window (frame x (96*2^N*k)) x j N := by
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin];exact fun _ _ _ => rfl
  | succ k ih =>
    rw [Nat.mul_succ] at l ⊢
    intro i r u
    rw [h.period N r (by omega) l (fun _ => u)]
    exact ih (by omega) i r u

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Stride
