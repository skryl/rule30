import Rule30.CopperGuardObserve

/-!
Two restrictions of the detector proved here. Unqualified positive
readings last arbitrarily long on every input. Every bounded family
of physical depths eventually saturates on every input.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard
open Queue (Panel launch panel)
open Plan (Target)
open Pulse (Word)

theorem spans (q : Panel) (a b w : Nat) :
    ∃ start≥b, ∀ t, start≤t → t≤start+w →
      Reading (q.stream a) q.P q.source t := by
  let k := a+b+w
  let n := 155*2^k-a
  have f : a+b+w<2^k := Nat.lt_two_pow_self
  have p : 0<q.P := q.e.positive q.i
  refine ⟨q.P*n, Nat.le_trans (by unfold n;omega) (Nat.le_mul_of_pos_left n p),?_⟩
  intro t l r
  have u := (Nat.le_div_iff_mul_le p).mpr (show n*q.P≤t by rw [Nat.mul_comm];exact l)
  have v : t/q.P≤n+w := by
    apply (Nat.div_le_iff_le_mul p).mpr
    have e := Nat.le_mul_of_pos_left w p
    rw [Nat.mul_comm (n+w),Nat.mul_add]
    omega
  have e : Reading (q.stream a) q.P q.source t ↔
      Reading (q.stream a) q.P q.source (q.P*(t/q.P)) := by
    rw [Reading,Reading,Nat.mul_div_cancel_left _ p]
  rw [e,interpretation]
  apply hit (k:=k) <;> unfold n at * <;> omega

theorem counterfeit (p : Target) (w : Word) (b span : Nat) :
    ∃ start≥b, ∀ t, start≤t → t≤start+span → High p w t := by
  unfold High
  have a : input p w=Queue.install (target p).prog 0 (encode w) := Queue.encoded ..
  rw [a]
  exact spans (panel (target p).prog) (launch 0 (encode w)) b span

theorem exhausted (q : Panel) (a D : Nat) :
    ∃ endTick, ∀ t≥endTick, ∀ d≤D,
      meter (q.stream a) q.P q.source d (t/q.P)=156 := by
  obtain ⟨k,f⟩ := roundUp q D
  have p : 0<q.P := q.e.positive q.i
  refine ⟨156*2^k*q.P,?_⟩
  intro t h d b
  obtain ⟨j,g⟩ := roundUp q d
  have u := (f k).mpr (Nat.le_refl _)
  have z := Nat.pow_le_pow_right (by decide : 0<2) ((g k).mp (by omega))
  rw [counted _ _ _ _ g,count]
  have l := (Nat.le_div_iff_mul_le p).mpr h
  have v := (Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).mpr
    (show (a/2^j+156)*2^j≤a+t/q.P by
      rw [Nat.add_mul]
      have := Nat.div_mul_le_self a (2^j)
      omega)
  omega

end Rule30.Rotor.Front.Pair.Compass.CopperGuard
