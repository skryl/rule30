import Rule30.CouplerStripeBankWindowArm

/-! Here only two initial sites vary. The lower input controls whether subsequent readings on the upper register can distinguish the two upper inputs. -/
namespace Rule30.WriteChain.Bank.Window
open Duplex (Bits)
open Carrier (Agree ray background)
open Strip.Head.Train.Compare.Order
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed displacement target tap)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

open Strip.Head.Train.Compare.Order.Bridge.Bank (get seed span phase)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (slot record empty)

variable {x : Row} {t : Nat} {q r : Bool}

def bits (q r : Bool) := 0x42fd60f56377f6daf2ecc4c022a0a2 + 2^29*q.toNat + 2^117*r.toNat

def pins (q r : Bool) : Row := fun i =>
  if i≤0 then background i else if i=30 then q else if i=118 then r
  else if i≤119 then (code true).testBit (i-1).toNat else false

theorem literalPins (q r : Bool) :
    pins q r 30=q ∧ pins q r 118=r ∧ pins q r 119=true := by
  cases q <;> cases r <;> decide +kernel

theorem free (q r q' r' : Bool) (i : Int) (a : i≠30) (b : i≠118) :
    pins q r i=pins q' r' i := by
  simp only [pins,if_neg a,if_neg b]

theorem word (q r : Bool) : Packet.Has (pins q r) 1 119 (bits q r) := by
  have f : ∀a b : Bool,∀i : Fin 119,(bits a b).testBit i.val=pins a b (1+i.val) := by
    decide +kernel
  exact fun i l => f q r ⟨i,l⟩

theorem changeBit (q r : Bool) (j : Int) (l : j≠30) :
    pins q r j=arm true r j := by
  rw [pins,arm,if_neg l]
  split
  · rfl
  by_cases b : j<118
  · rw [if_pos b,if_neg (by omega),if_pos (by omega)]
  rw [if_neg b]
  by_cases e : j=118
  · rw [if_pos e,if_pos e]
  rw [if_neg e,if_neg e]
  by_cases a : j=119
  · subst j
    decide +kernel
  rw [if_neg (by omega),decide_eq_false a]

theorem lower (q r : Bool) : installed (pins q r) 0 0 empty q := by
  have a := (both (armed true r)).1
  have g := a.1
  have h := a.2.2
  rw [Bridge.Bank.Shield.firstRank] at g h
  rw [installed,Bridge.Bank.Shield.firstRank]
  refine ⟨?_,(literalPins q r).1,?_⟩
  · intro i l
    have e := changeBit q r i (by omega)
    exact (show ray (pins q r) 0 i=ray (arm true r) 0 i by
      simpa only [ray,Rule30.run,Int.natCast_zero,Int.sub_zero] using e).trans (g i l)
  exact (changeBit q r 31 (by decide)).trans h

theorem selected (r : Bool) : pair (pins true r) 0 true r := by
  have e : pins true r=arm true r := by
    funext i
    by_cases f : i=30
    · rw [f,(literalPins _ _).1,(digits _ _).1]
    exact changeBit _ _ _ f
  rw [e]
  exact armed _ _

end Rule30.WriteChain.Bank.Window
