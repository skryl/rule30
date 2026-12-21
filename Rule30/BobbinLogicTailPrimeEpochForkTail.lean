import Rule30.BobbinLogicTailPrimeEpochForkSites
import Rule30.BobbinLogicTailPrimeEpochReleasePlace

/-!
To present the selector at a chosen time one uses inverse carrier
steps. On the 36-site western stock one complete spatial period
always synchronizes the inverse pair.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
open Rule30.Carrier (ray Agree)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000


open Rule30.Commands (back back_at Op)

def edge (t k : Nat) := ray stock t (-↑k)
def Tail (x : Row) (n t : Nat) :=
  ∀ k : Nat, 36*n ≤ k → x (-↑k) = edge t k

private theorem synchronizes (t : Nat) (u v : Op) (m : Nat) (hm : 36 ≤ m) :
    back (edge t) u m = back (edge t) v m := by
  have table (s : Fin 3) (a b : Bool) :
      back (fun k : Nat => wind s.val (-↑k)) (a,b) 36 =
      back (fun k : Nat => wind s.val (-↑k)) (false,false) 36 := by
    decide +revert +kernel
  have e : edge t = fun k : Nat => wind (pos t).val (-↑k) := by
    funext k
    rw [edge,run,wind,wind,show pos (pos t).val=pos t by apply Fin.ext;simp only [pos];omega]
  rw [e]
  induction hm with
  | refl => exact (table (pos t) u.1 u.2).trans (table (pos t) v.1 v.2).symm
  | step _ ih => rw [back,back,ih]

theorem restore {x : Row} {n t : Nat} (h : Tail (ray x 1) n (t+1)) : Tail x (n+1) t := by
  intro k hk
  let b := 36*n
  have bg (i : Nat) : edge (t+1) (b+i) = edge (t+1) i :=
    same _ _ _ (by unfold b; omega)
  have left (i : Nat) : ray x 1 (-↑(b+i)) = edge (t+1) i :=
    (h _ (Nat.le_add_right _ _)).trans (bg i)
  have right (i : Nat) : ray (ray stock t) 1 (-↑(b+i)) = edge (t+1) i := by
    rw [← Carrier.add]
    exact bg i
  have ge : b+36 ≤ k := by unfold b; omega
  have e := (back_at x b _ left (k-b)).trans
    ((synchronizes _ _ _ _ (by omega)).trans (back_at _ b _ right (k-b)).symm)
  rw [Nat.add_sub_of_le (show b ≤ k by omega)] at e
  exact congrArg Prod.snd e

theorem recover {x : Row} {k t : Nat} (n : Nat)
    (h : Tail (ray x n) k (t+n)) : Tail x (k+n) t := by
  induction n generalizing k with
  | zero => rw [Transit.Wake.start] at h;exact h
  | succ n ih =>
    rw [Carrier.add,←Nat.add_assoc] at h
    rw [show k+(n+1)=k+1+n by omega]
    exact ih (restore h)
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
