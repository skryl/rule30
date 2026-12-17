import Rule30.TrackFlagClusterHistory

/-! After a start at r, the suffix from r alone gives every
answer after at most L iterated m+1 times on r. The startup
bound holds for arbitrary binary traces. -/
namespace Rule30.TrackPairRead.Cluster
open Fresh (fromTick)
set_option Elab.async false
set_option maxHeartbeats 1700000

def horizon (m r : Nat) := r+logs (m+1) r

def listen (p : CTS.Program) (m : Nat) (g : Nat → Bool) (r t : Nat) :=
  if horizon m r≤t then query p m (fun i => g (i-r)) t else false

variable {p : CTS.Program} {m i t r : Nat}

theorem smaller (m t : Nat) : logs m t≤t := by
  induction m generalizing t with
  | zero => exact Nat.le_refl _
  | succ m ih => exact Nat.le_trans (ih _) (Nat.log2_le_self t)

theorem exponential (k : Nat) : 2*k≤2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases d : k=0
    · subst k;decide
    rw [Nat.pow_succ];omega

theorem half (m t : Nat) : 2*logs (m+1) t≤t := by
  by_cases d : t=0
  · rw [d,logs,Nat.log2_zero]
    have h := smaller m 0
    omega
  have a := Nat.le_trans (exponential _) (Nat.log2_self_le d)
  rw [logs]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (smaller _ _)) a

theorem twice (h : t≤2*r+1) : t.log2≤r.log2+1 := by
  by_cases d : t=0
  · rw [d,Nat.log2_zero];omega
  have y := Nat.lt_log2_self (n:=r)
  have k : t.log2<r.log2+1+1 := (Nat.log2_lt d).mpr (by rw [Nat.pow_succ];omega)
  omega

theorem increment (m : Nat) (h : t≤r+1) : logs m t≤logs m r+1 := by
  induction m generalizing r t with
  | zero => exact h
  | succ m ih => exact ih (twice (by omega))

theorem after (l : horizon m r≤t) (h : i∈visits p m t) : r≤i := by
  have a := (history h).2
  by_cases d : 2*r≤t
  · have := half m t
    omega
  have y : logs (m+1) t≤logs (m+1) r+1 := increment m (twice (by omega))
  unfold horizon at l
  omega

theorem agrees (p : CTS.Program) (m : Nat) (f : Nat → Bool) (r t : Nat) :
    listen p m (fromTick f r) r t=if horizon m r≤t then query p m f t else false := by
  rw [listen]
  split
  · rename_i h
    apply factors
    intro i g
    dsimp only [fromTick]
    rw [Nat.add_sub_of_le (after h g)]
  rfl

end Rule30.TrackPairRead.Cluster
