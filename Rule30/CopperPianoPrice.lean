import Rule30.CopperAriaResult
import Rule30.DoubleRelayBobbinTrackLatchFixed
import Rule30.DoubleRelayBobbinTrackLatchGaps

/-! A command date determines the complete queue by its odd part and power of two. The phase-zero write has a fixed next age for every eight-phase payload. -/
namespace Rule30.Copper.Piano
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch (initial seed table Emitter)
open GuardFork (Socket)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open CopperGuard.Two (hitAt)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

/-- The queue immediately after the singleton's phase-zero write. -/
def successorWord := (CTS.next (seed [])).tape

theorem successor_fixed (P : Word) : (CTS.next (seed P)).tape=successorWord := rfl

theorem price (k : Nat) : age (k+1) successorWord=2099206*2^k := by
  rw [age,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm]
  rfl

theorem unique {i j : Nat} {u v : Word} (a : age i u=age j v) : i=j ∧ u=v := by
  have lower {s t : Nat} {x y : Word} (h : age s x=age t y) : t≤s := by
    apply Nat.le_of_not_gt
    intro z
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show s+1≤t by omega)
    rw [age,age,Nat.pow_add,Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc] at h
    have e := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos s) h
    omega
  have e := Nat.le_antisymm (lower a.symm) (lower a)
  subst j
  rw [age,age] at a
  have h := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos i) a
  exact ⟨rfl,Queue.Binary.injective u v (by omega)⟩

theorem width (P : Word) : 14≤(Queue.Fast.raw (table P)).length := by
  change 14≤(_::_::_::_::_::_::_::_::_::_::_::_::_::_::_ : Word).length
  simp

theorem resolution (q : Socket) {P : Word} (e : q.prog=table P) : 128<q.period := by
  have a : 14≤q.width := by rw [Socket.width,e];exact width P
  have l : 8≤q.power := by unfold Socket.power Socket.halves;omega
  exact Nat.lt_of_lt_of_le (by decide : 128<2^8) (Nat.pow_le_pow_right (by decide) l)

end Rule30.Copper.Piano
