import Rule30.TrackLyricWestProbeMarker

/-! The binary depth itself starts with k ones and then 001 on a
terminal visit, or k ones and then 000 on a live visit. This is the
depth measured from the fresh pairs, before the gauge arithmetic. -/
namespace Rule30.TrackLyric.West.Probe.Stretch
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 1500

variable {H j k n h r s t : Nat} {w v : Word} {p : CTS.Program}

theorem depth (o : opening p w k t) (b : wide p w s (date p w k t))
    (e : date p w k t=s+r) :
    high (rawData (trace p w) s r)=2^exponent p*
      (Queue.body w+1+scale k (line p w k)+shift k (Empty.tailAt p w k))+1 := by
  have y := pos b
  cases r with
  | zero => omega
  | succ r =>
    have z := (measured o).1
    have d : Queue.stamp p w=period p*(Queue.body w+1)+1 := by
      rw [Queue.stamp,Queue.formula,Nat.pow_zero,Nat.one_mul];rfl
    rw [e] at b
    unfold wide at b
    rw [high,suffix,trace,short (edge p w) (by omega) (by omega),size,extent,
      Nat.mul_add,Nat.mul_add]
    rw [date,stamp,(dyadic p).1,Nat.mul_assoc] at e
    rw [(dyadic p).1,Nat.mul_assoc] at z d
    omega

theorem above (b : 1<2^j) (m : h<2*8^n) :
    2^j*h+1<2*2^(j+3*n) ∧
      ((2^j*h+1)/2^(j+3*n)=if 8^n≤h then 1 else 0) := by
  have y := Nat.mul_le_mul_left (2^j) (show h+1≤2*8^n from m)
  rw [Nat.mul_succ,Nat.mul_left_comm _ 2] at y
  rw [Nat.pow_add,Nat.pow_mul,show (2:Nat)^3=8 by rfl]
  have a : 2^j*h+1<2*(2^j*8^n) := by omega
  refine ⟨a,?_⟩
  split
  next cond =>
    have g := Nat.mul_le_mul_left (2^j) cond
    have z : 0<2^j*8^n := by omega
    have u := (Nat.le_div_iff_mul_le z).mpr (by rw [Nat.one_mul];omega :
      1*(2^j*8^n)≤2^j*h+1)
    have v := (Nat.div_lt_iff_lt_mul z).mpr a
    omega
  next e =>
    have g := Nat.mul_le_mul_left (2^j) (Nat.lt_of_not_ge e)
    rw [Nat.mul_succ] at g
    exact Nat.div_eq_of_lt (by omega)

theorem preamble (o : opening p w k t) (a : 0<k) (l : large p w k)
    (b : wide p w s (date p w k t)) (e : date p w k t=s+r) :
    let H := high (rawData (trace p w) s r)
    cut H=exponent p+3*Empty.tailAt p w k ∧
      first H=8*(2^k-1)+(if line p w k=[] then 1 else 0) := by
  let n := Empty.tailAt p w k
  let h := Queue.body w+1+scale k (line p w k)
  let R := 2^exponent p*h+1
  have g : high (rawData (trace p w) s r)=(2^k-1)*2^(exponent p+3*n+3)+R := by
    rw [depth o b e,Nat.pow_add _ _ 3,Nat.pow_add _ (exponent p) (3*n),Nat.pow_mul,
      show (2:Nat)^3=8 by rfl,Nat.mul_add (2^exponent p) _ (shift k _),
      shift,Nat.pow_succ 8]
    unfold R h n
    ac_rfl
  have m := above (dyadic p).2 (band l).1
  have u := lead a (show 0<R by unfold R;omega) m.1 g
  have y := m.2
  simp only [(band l).2] at y
  exact ⟨u.1,u.2.trans (congrArg (8*(2^k-1)+·) y)⟩

theorem status (o : opening p w k t) (a : 0<k) (l : large p w k)
    (b : wide p w s (date p w k t)) (e : date p w k t=s+r) :
    mark (rawData (trace p w) s r) ↔ line p w k=[] := by
  rw [mark,(preamble o a l b e).2]
  by_cases q : line p w k=[] <;> simp [q] <;> omega

end Rule30.TrackLyric.West.Probe.Stretch
