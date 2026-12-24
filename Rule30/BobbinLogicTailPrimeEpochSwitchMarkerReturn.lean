import Rule30.BobbinLogicTailPrimeEpochSwitchMarkerPacket
import Rule30.BobbinLogicTailPrimeEpochCycleWait

/-! A live collision which leaves any prescribed finite western suffix
unchanged in the translated frame. The waiting time depends only on the
size to preserve, never on the incoming bit or on any packet contents. -/

namespace Rule30.WriteChain.Marker

open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle.Port (Returns)

set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

theorem west {w v : Tape} {k : Nat} (same : ∀ i, k ≤ i → w i=v i)
    (t j : Nat) (h : k≤j) : evolve w t j=evolve v t j := by
  induction t generalizing j with
  | zero => exact same j h
  | succ t ih => rw [evolve,evolve,shift,shift,ih _ (by omega),ih _ (by omega),ih _ h]

/-- Reference orbit in which the incoming four-cell marker is absent.
Site zero is now the selector, so the right half-line is blank. -/
def reference (d : Nat) (w : Tape) : Row := fun z =>
  if 0 < z then false else w (2*d-1+(-z).toNat)

theorem blankPeriod (d n : Nat) (w : Tape) : Returns (reference d w) (n+1) (2^n) := by
  induction n with
  | zero =>
    intro z hz
    change reference d w z = step (reference d w) (z+1)
    rw [step,localRule,show z+1-1=z by omega]
    have a : reference d w (z+1)=false := if_pos (by omega)
    have b : reference d w (z+1+1)=false := if_pos (by omega)
    rw [a,b]
    simp
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_comm]
    exact ih.extend

theorem comparison (d : Nat) (c x y : Bool) (tail : Tape) (j : Nat) (hj : 4≤j) :
    let w := station d c x y tail
    w j = slice (reference d w) (↑(2*d-1:Nat)) 0 j := by
  dsimp only
  rw [slice,run,reference]
  by_cases h : j < 2*d-1
  · rw [if_pos (by omega),station,if_pos h,clear _ _ hj]
  rw [if_neg (by omega)]
  congr 1
  omega

/-- The marker affects no cell at offset four or higher. The reference
orbit therefore supplies the exact future operands, even though the
output bit can differ between runs. -/
theorem retained (d n : Nat) (hd : 4≤d) (c x y : Bool) (tail : Tape)
    (period : Returns (reference d (station d c x y tail)) (n+1) d) (j : Nat)
    (lo : 4≤j) (hi : j<n) :
    evolve (station d c x y tail) d j = tail j := by
  let w := station d c x y tail
  let z : Int := -(↑j+1)
  have e : reference d w z = tail j := by
    rw [reference,if_neg (by unfold z;omega)]
    rw [show 2*d-1+(-z).toNat=2*d+j by unfold z;omega]
    rw [show w=station d c x y tail by rfl,station,if_neg (by omega),
      if_neg (by omega),show 2*d+j-2*d=j by omega]
  rw [west (comparison d c x y tail) d j lo,←physical,slice]
  rw [show (↑(2*d-1:Nat):Int)-↑d-↑j=z+↑d by unfold z;omega]
  exact (period z (by unfold z;omega)).symm.trans e

/-- The terminal packet needs four ticks. Earlier packets wait for
the entire remaining physical layout to return. -/
def delay (n : Nat) := if n≤4 then 4 else 2^n

theorem spacing (n : Nat) : ∃k, delay n = 4*(k+1) := by
  unfold delay
  split
  · exact ⟨0,rfl⟩
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤n by omega)
    have h : 0 < 2^i := Nat.pow_pos (by decide)
    refine ⟨2^i-1,?_⟩
    rw [Nat.pow_add,show 2^i-1+1=2^i by omega]

theorem delayMin (n : Nat) : 4 ≤ delay n := by
  obtain ⟨k,h⟩ := spacing n
  omega

def put (c : Bool) (tail : Tape) : Tape := fun j =>
  if j<4 then corridor c j else tail j

private theorem head {w : Tape} {c : Bool} (h : Marked w c) (j : Nat) (hj : j<4) :
    w j = corridor c j := by
  match j with
  | 0 => exact h.1
  | 1 => exact h.2.1
  | 2 => exact h.2.2.1
  | 3 => exact h.2.2.2
  | _+4 => omega

/-- The new control word and every unconsumed site up to the specified
width are correct simultaneously. -/
theorem one (n : Nat) (c x y : Bool) (tail : Tape) (j : Nat) (hj : j<n) :
    evolve (station (delay n) c x y tail) (delay n) j = put (gate c x y) tail j := by
  rw [put]
  split
  · obtain ⟨k,e⟩ := spacing n
    rw [e]
    exact head (collision k c x y tail) _ (by omega)
  · apply retained _ n (delayMin n) _ _ _ _ _ j (by omega) hj
    have h : delay n=2^n := if_neg (by omega)
    rw [h]
    exact blankPeriod _ _ _

end Rule30.WriteChain.Marker
