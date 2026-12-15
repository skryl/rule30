import Rule30.ForwardLoomDuelRun

/-! At the sampled tick the whole row factors into a fixed lower
arm indexed by n, and an upper arm indexed by m and one bit.
The only shared parameter is chronological input length. -/
namespace Rule30.SparseTag.Duel
open Rotor.Front.Pair.Compass.Queue (launch formula twice)
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (seed)
open ForwardLoom.Duel (Layout pin number arrive ray reading crossing commonReading)
open ForwardLoom.Switch.Probe (key)

def cell (N m : Nat) := pin (arm N m)
def lower (N n : Nat) := 15+arrive (arm N n)
def level (N : Nat) (b : Bool) := if b then sense N else !sense N
def carrier (N m : Nat) (b : Bool) : Row := fun i =>
  if i=cell N m then level N b
  else (seed program).row (2^(address N))
    ((seed program).tap (address N+1)+(i-cell N m))
def eastern (N m : Nat) (b : Bool) := key (number (arm N m)) (carrier N m b)

variable (m n : Nat) (b : Bool)

theorem sample : opening m n b (cell (size m n) m)=level (size m n) b := by
  have a : opening m n b (cell (size m n) m)=sense (size m n) ↔ b=true :=
    bit m n b
  rw [level]
  split
  · exact a.mpr (by assumption)
  exact Bool.eq_not_of_ne (mt a.mp (by assumption))

theorem picture : opening m n b=(plan m n b).picture (payload m n b) := by
  rw [opening,installed]
  exact (plan m n b).seen _ (enough m n b) _ (arrival m n b)

theorem factor : opening m n b=ForwardLoom.Duel.join (eastern (size m n) m b) (lower (size m n) n) := by
  let N := size m n
  let j := arm N m
  let k := arm N n
  change opening m n b=reading j k (carrier N m b)
  funext i
  rcases Int.lt_trichotomy i (cell N m) with h|e|h
  · rw [picture,Layout.picture]
    exact commonReading j k _ _ _ h
  · rw [e,sample,crossing _ _ _ _ (by exact Int.le_refl _),carrier,if_pos rfl]
  rw [picture,Layout.picture]
  change reading j k _ i=reading j k _ i
  rw [crossing _ _ _ _ (Int.le_of_lt h),crossing _ _ _ _ (Int.le_of_lt h),
      carrier,if_neg (Int.ne_of_gt h)]
  have e (u : Bits) :
      launch (address N) u=2^(address N)+2^(address N+1)*(Rotor.Front.Pair.Compass.Queue.body u/2) := by
    rw [formula,Nat.mul_add,Nat.mul_one,Nat.pow_succ,Nat.mul_assoc,Rotor.Front.Pair.Compass.Queue.twice,Nat.add_comm]
  change (seed program).row (launch (address N) (payload m n b))
    ((seed program).tap (address N+1)+(i-cell N m))=_
  rw [e,(seed program).periodic _ _ _ _ (by omega)]

theorem exchange : changed m n b=opening m n (!b) := by
  funext i
  rw [changed,Rotor.Front.Pair.Compass.Queue.Flare.Copy.flip]
  split
  · rename_i h
    change i=cell (size m n) m at h
    rw [h,sample,sample,level,level]
    cases b <;> simp
  rename_i h
  rw [picture,picture]
  exact (plan m n b).outside (plan m n (!b)) rfl rfl rfl _ _ _ h

end Rule30.SparseTag.Duel
