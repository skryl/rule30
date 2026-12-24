import Rule30.BobbinLogicTailPrimeEpochSwitchScanPhysical
import Rule30.BobbinLogicTailPrimeEpochSwitchScanPrefix

/-! A simultaneous encoding of every sweep. The first n instructions
at date t are equivalent to exactly 2n raw rays all on row t. -/

namespace Rule30.WriteChain.Scan

set_option maxHeartbeats 4000000

variable {w v : Wave} {q n : Nat}

theorem storedAt (w : Wave) (c : Bool) (q t : Nat) :
    cell w c q t=store (front w c (q+2) t) := by
  rw [cell,store,front,show q+2-1=q+1 by omega]

theorem inPlace (h : Follows w) (c : Bool) (l : 1≤q) (t : Nat) :
    cell w c q (t+1)=write (front w c q t) (cell w c q t) := by
  rw [storedAt w c q (t+1),transfer h c l]
  rfl

/-- Recover a past cell on the same pair of rays. No site at a negative
time or at a negative cell index is used. -/
theorem unroll (h : Follows w) (c : Bool) (r t k i : Nat) (hi : k≤i) :
    back (word w c r t) k i = cell w c (r+2*i) (t+(i-k)) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [back,undo,ih i (by omega),ih (i+1) (by omega),
        show r+2*(i+1)=r+2*i+2 by omega,show t+(i+1-k)=t+(i-k)+1 by omega,
        show t+(i+1-(k+1))=t+(i-k) by omega,storedAt w c (r+2*i),readback,
        inPlace h _ (by omega),invert]

def rowWord (w : Wave) (c : Bool) (r t : Nat) : Word :=
  fun i => cell w c (r+2*i) t

theorem flatten (h : Follows w) (c : Bool) (r t : Nat) :
    simultaneous (word w c r t) = rowWord w c r t := by
  funext i
  rw [simultaneous,unroll h _ _ _ _ _ (Nat.le_refl _),Nat.sub_self,Nat.add_zero]
  rfl

/-- The word law expressed entirely with physical cells sampled on
one row at each date. -/
theorem allAtOnce (h : Follows w) (c : Bool) {r : Nat} (hr : 1≤r) (s t : Nat) :
    rowWord w c r (s+t) =
      simultaneous (evolve (ports w c r s) (word w c r s) t) := by
  rw [←flatten h,whole h _ hr]

theorem compare (a : Follows w) (b : Follows v) (c d : Bool) (r t s : Nat) :
    Agree n (word w c r t) (word v d r s) ↔
    Agree n (rowWord w c r t) (rowWord v d r s) := by
  rw [←flatten a,←flatten b,same_width]

theorem rawPair (w : Wave) (c : Bool) (r t i : Nat) :
    get (rowWord w c r t i)=(w c t (r+2*i+2), w c t (r+2*i+1)) := by
  rw [rowWord,storedAt,readback,front,show r+2*i+2-1=r+2*i+1 by omega]

end Rule30.WriteChain.Scan
