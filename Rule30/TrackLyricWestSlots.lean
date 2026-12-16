import Rule30.TrackLyricWestDigits
import Rule30.TrackPairReadScan

/-! Numbered slots for direct numeric launches. A power of two
times the round number leaves room for every offset in its photos.
The inverse uses the word bit length and division only. -/
namespace Rule30.TrackLyric.West.Slots
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 920000
set_option maxRecDepth 1000

def block (p : CTS.Program) := 64*period p
def span (p : CTS.Program) (q : Nat) := block p*2^((q+1).log2+1)
def base (p : CTS.Program) (q : Nat) := span p q*(q+1)
def slot (p : CTS.Program) (q i : Nat) := base p q+i
def label (p : CTS.Program) (n : Nat) :=
  let h := n/block p
  h/2^(h.log2/2+1)-1
def column (p : CTS.Program) (n : Nat) := n%span p (label p n)

variable {p : CTS.Program} {q n i j : Nat}

theorem pos (p : CTS.Program) : 0<block p := Nat.mul_pos (by decide) (positive p)
theorem wide (p : CTS.Program) (q : Nat) : 0<span p q :=
  Nat.mul_pos (pos p) (Nat.two_pow_pos _)

theorem beyond (p : CTS.Program) (q : Nat) : block p*(q+1)<span p q :=
  Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (pos _)

theorem nextBase (p : CTS.Program) (e : q<n) : base p q+span p q≤base p n := by
  have z : (q+1).log2≤(n+1).log2 := (Nat.le_log2 (by omega)).mpr
    (Nat.le_trans ((Nat.le_log2 (by omega : q+1≠0)).mp (Nat.le_refl _)) (by omega))
  have a : span p q≤span p n :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ z))
  rw [base,←Nat.mul_succ]
  exact Nat.mul_le_mul a (by omega)

theorem bounds (a : i<span p q) :
    slot p q i/block p/2^((q+1).log2+1)=q+1 := by
  rw [Nat.div_div_eq_div_mul,←span,slot,base,Nat.add_comm,Nat.add_mul_div_left _ _ (wide p q),
    Nat.div_eq_of_lt a,Nat.zero_add]

theorem height (a : i<span p q) : (slot p q i/block p).log2/2=(q+1).log2 := by
  let d := (q+1).log2
  let h := slot p q i/block p
  have z : h/2^(d+1)=q+1 := bounds a
  have x : 2^(2*d+1)≤h := by
    rw [show 2*d+1=d+(d+1) by omega,Nat.pow_add]
    apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp
    rw [z]
    exact (Nat.le_log2 (by omega)).mp (Nat.le_refl _)
  have y : h<2^(2*d+2) := by
    rw [show 2*d+2=d+1+(d+1) by omega,Nat.pow_add]
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp
    rw [z]
    exact Nat.lt_log2_self
  have e : h≠0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) x)
  have := (Nat.le_log2 e).mpr x
  have := (Nat.log2_lt e).mpr y
  change h.log2/2=d
  omega

theorem inverse (a : i<span p q) : label p (slot p q i)=q := by
  unfold label;dsimp only
  rw [height a,bounds a,Nat.add_sub_cancel]

theorem address (a : i<span p q) : column p (slot p q i)=i := by
  rw [column,inverse a,slot,base,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a]

theorem ordered (a : i<span p q) (e : q<n) : slot p q i<slot p n j := by
  have := nextBase p e
  unfold slot
  omega

end Rule30.TrackLyric.West.Slots
