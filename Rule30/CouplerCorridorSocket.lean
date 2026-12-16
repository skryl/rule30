import Rule30.CouplerCorridorOutcome
import Rule30.CompassQueueFlareKeyPrepare
import Rule30.WatchHeadCanalFit

/-! Leave the data ray and everything above it intact. Only the
seven fixed low neighbors and the non-opening western profile are
specified. The guard condition on the four eastern cells remains
a hypothesis about the live ray. -/
namespace Rule30.Coupler.Corridor.Terminal
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend.Rise
open Center (word_bit driven)
open Center.Reverse (word crop short)
open Center.Masks (word_next)
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option Elab.async false

variable {x : Row} {a : Int} {m t n : Nat} {b : Bool}

open Queue.Tower.Sentry.Canal.Latch (fit fitted)
open Quick.Seven.Library.Steer.Back (repair)
variable {D : Nat}

def strip (D : Nat) : Row := fun i => (6:Nat).testBit (i-(edge D+17)).toNat
def lower (x : Row) (D : Nat) := fit x (length D) (pin D-1) (strip D)
def socket (x : Row) (D : Nat) := grow (lower x D) D
def ray (D : Nat) := pin D-↑(length D)
def guarded (x : Row) (D : Nat) :=
  ∀ i : Nat,i<4 → run x (length D) (pin D+1+↑i)=false
def data (x : Row) (D : Nat) := run x (length D) (pin D)

def stencil (D : Nat) : Row := fun i =>
  if i<edge D then bit (37+(i-edge D))
  else (Key.label 2).testBit (i-edge D).toNat

theorem assembled (x : Row) (D : Nat) :
    socket x D=repair (lower x D) (length D) (edge D+16) (stencil D) := by
  let t := length D-1
  have e : ∀ i≤edge D+16,goal (lower x D) D i=stencil D i := by
    intro i l
    rw [goal,stencil,if_pos (by omega : i<edge D+17)]
  rw [socket,grow,show length D=t+1 by unfold t length;omega,
    repair,repair,Key.identical e]

theorem direct (x : Row) (D t : Nat) (i : Int) (h : ray D+↑t≤i) :
    run (lower x D) t i=run x t i := by
  induction t generalizing i with
  | zero =>
    exact (fitted x (length D) (pin D-1) (strip D)).2 0
      (Nat.zero_le _) _ (by unfold ray at h;omega)
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem retained (x : Row) (D t : Nat) (i : Int) (h : ray D+↑t≤i) :
    run (socket x D) t i=run x t i := by
  rw [socket,keeps _ _ _ _ (by unfold splice;unfold ray pin at h;omega),direct _ _ _ _ h]

theorem offered (h : guarded x D) : Offered (lower x D) D (data x D) := by
  change word _ _ (7+(1+4))=_
  rw [append,
    show edge D+17+↑(7:Nat)=pin D by unfold pin;omega]
  have v : word (run (lower x D) (length D)) (edge D+17) 7=6 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases g : i<7
    · rw [word_bit _ _ g,lower,(fitted ..).1]
      refine (if_pos (by unfold pin;omega : edge D+17+↑i≤pin D-1)).trans ?_
      rw [strip,show (edge D+17+↑i-(edge D+17)).toNat=i by omega]
    have r := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt g)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) r),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 6<2^7) r)]
  have a : word (run (lower x D) (length D)) (pin D+1) 4=0 := by
    apply Center.word_zero
    intro i l
    rw [direct _ _ _ _ (by unfold ray;omega),h i l]
  rw [v,show 1+4=4+1 by decide,word,a,Nat.mul_zero,Nat.add_zero,direct _ _ _ _ (by unfold ray;omega)]
  rfl

theorem decision (g : guarded x D) (v : 0<D) :
    Column.detects (socket x D) ↔ data x D=false := (offered g).detected v

end Rule30.Coupler.Corridor.Terminal
