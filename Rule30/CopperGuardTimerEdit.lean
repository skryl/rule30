import Rule30.CopperGuardTimerCause

/-!
Operational diagnostic. Flip a literal physical site at one
ordinary tick, keep every earlier row, then resume Rule 30.
The two command sensitivities apply on these edited histories
while the original tap coordinates stay fixed.
-/
namespace Rule30.Copper.GuardTimer
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (Program)
open GuardSentinel (film seed socket whenAt)
open CopperGuard (altered)
open Queue.Binary (pop)

variable (p : Program) (w : Word)

def tap (j : Nat) := (GuardBeacon.board p w).tap j

def edit (j u : Nat) (n : Nat) : Row := fun z =>
  altered (seed p w) (whenAt p w u) (tap p w j-(socket p w).station)
    (whenAt p w n) (z-(socket p w).station+↑(whenAt p w n))

def test (j u k n : Nat) :=
  command (GuardBeacon.board p w) (Queue.Fast.shape (socket p w).prog) (edit p w j u) k n

theorem before (j u n : Nat) (h : n<u) : edit p w j u n=film p w n := by
  have a : whenAt p w n<whenAt p w u :=
    Nat.mul_lt_mul_of_pos_left h (Nat.two_pow_pos _)
  funext i
  rw [edit,altered,if_pos a]
  rfl

theorem reversal (j u : Nat) :
    edit p w j u u (tap p w j)≠film p w u (tap p w j) := by
  rw [edit,altered,if_neg (Nat.lt_irrefl _),Nat.sub_self,run,Copper.flip,if_pos rfl]
  exact (show ∀ b : Bool,(!b)≠b by decide) _

theorem headEdit {k n d : Nat} (e : jump p w k n=some d) :
    test p w (k+1) n k n≠some d :=
  changes _ _ e (reversal p w (k+1) n).symm

theorem popEdit {k n d : Nat} (e : jump p w k n=some d) :
    let u := n+pop k (bit p w k n)
    n<u ∧ u≤n+d ∧ ∃ r,test p w (k+2) u k n=some r ∧
      (r=d+2^(k+2) ∨ d=r+2^(k+2)) := by
  have h := online (GuardBeacon.board p w) _ _ _ _ _ e
  exact ⟨h.1,h.2,difference _ _ e (before p w (k+2) _ _ h.1) (reversal p w (k+2) _)⟩

end Rule30.Copper.GuardTimer
