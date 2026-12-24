import Rule30.BobbinLogicTailPrimeEpochSwitchScanJump

/-! Each group of five extra west-moving rays costs at most
one doubling of a common period. No constraint is placed on the
original contents of these rays or on the rest of the east. -/

namespace Rule30.WriteChain.Scan.West

open Carrier (ray advance)
open Clock (Returns)

set_option maxHeartbeats 5000000

variable {x : Row} {i : Int} {s p t : Nat}

theorem Jump.pair (h : Jump x i s p) :
    Returns x (i+2) (s+p+2) (p+p) := by
  have u := h.full.later (show s≤s+p+2 by omega)
  have a : Returns x (i+1) (s+p+2) (p+p) := by
    apply u.extend
    rw [h.latch _ (by omega),h.latch _ (by omega)]
  rw [show i+2=i+1+1 by omega]
  apply a.extend
  rw [show i+1+1=i+2 by omega,←Nat.add_assoc,
    h.again _ (by omega),h.again _ (by omega),Bool.not_not]

private theorem settle (h : Returns x i s p) (hp : 0<p) (h1 : ¬Low x i s) :
    Returns x (i+1) (s+p) p := by
  rcases alternatives h hp with a | a
  · exact a
  have z := a.before
  rw [Int.add_sub_cancel] at z
  exact False.elim (h1 z)

theorem Jump.third (h : Jump x i s p) (hp : 0<p) :
    Returns x (i+3) (s+3*p+2) (p+p) := by
  rw [show i+3=i+2+1 by omega,show s+3*p+2=s+p+2+(p+p) by omega]
  exact settle h.pair (by omega) (h.again.variable _)

/-- The third following ray cannot be permanently zero. That would
make the delayed complement permanently one. -/
theorem Jump.active (h : Jump x i s p) (t : Nat) : ¬ Low x (i+3) t := by
  intro z
  have high (k : Nat) (hk : t+s+p+2≤k) : ray x k (i+2)=true := by
    have l := z (k+1) (by omega)
    rw [advance,show i+3-2=i+1 by omega,show i+3-1=i+2 by omega,
      h.latch _ (by omega),z k (by omega)] at l
    simpa [localRule] using l
  have a := h.again (t+s+p+2) (by omega)
  rw [high _ (by omega),high _ (by omega)] at a
  contradiction

theorem Jump.fourth (h : Jump x i s p) (hp : 0<p) :
    Returns x (i+4) (s+5*p+2) (p+p) := by
  rw [show i+4=i+3+1 by omega,show s+5*p+2=s+3*p+2+(p+p) by omega]
  exact settle (h.third hp) (by omega) (h.active _)

/-- Try each of the five rays in turn. The first jump excludes a
second jump over the rest of the block. -/
theorem five (h : Returns x i s p) (hp : 0<p) :
    Returns x (i+5) (s+5*p+2) (p+p) := by
  rcases alternatives h hp with a|a
  · rcases alternatives a hp with b|b
    · rcases alternatives b hp with c|c
      · rcases alternatives c hp with d|d
        · rcases alternatives d hp with e|e
          · have u := e.times 2
            rw [Nat.mul_two] at u
            exact (u.later (by omega)).narrow (by omega)
          exact (e.full.later (by omega)).narrow (by omega)
        exact (d.pair.later (by omega)).narrow (by omega)
      exact (c.pair.later (by omega)).narrow (by omega)
    exact ((b.third hp).later (by omega)).narrow (by omega)
  exact (a.fourth hp).narrow (by omega)

/-- A period bound through 5*k additional positions. -/
theorem blocks (h : Returns x i s p) (hp : 0<p) (k : Nat) :
    Returns x (i+↑(5*k:Nat)) (s+5*(p*2^k-p)+2*k) (p*2^k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have l : p≤p*2^k := Nat.le_mul_of_pos_right p (Nat.two_pow_pos _)
    have e := five ih (by omega)
    rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two,
      show i+↑(5*(k+1):Nat)=i+↑(5*k:Nat)+5 by omega,
      show s+5*(p*2^k+p*2^k-p)+2*(k+1)=s+5*(p*2^k-p)+2*k+5*(p*2^k)+2 by omega]
    exact e

end Rule30.WriteChain.Scan.West
