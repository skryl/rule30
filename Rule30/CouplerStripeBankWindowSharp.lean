import Rule30.CouplerStripeBankWindowArm

/-! All four pairs at an arbitrary pair of meeting dates. All four initial rows share the full western receiver and have exactly the same incident trace before the first date. -/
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

def row (t : Nat) (a b : Bool) : Row :=
  shift (arm a b) (-displacement t 0)

theorem initial (a b c d : Bool) : Agree 29 (arm a b) (arm c d) := by
  have f := (both (armed a b)).1.1
  have g := (both (armed c d)).1.1
  rw [Bridge.Bank.Shield.firstRank] at f g
  intro j l
  have e := (f j (by omega)).trans (g j (by omega)).symm
  simpa only [ray,Rule30.run,Int.natCast_zero,Int.sub_zero] using e

theorem identical (t : Nat) (a b c d : Bool) :
    Agree 0 (row t a b) (row t c d) ∧ quiet (row t a b) (row t c d) t := by
  have h : Agree (2*↑t) (row t a b) (row t c d) := by
    intro i l
    rw [row,row,shift,shift,displacement,Bridge.Bank.Shield.firstRank]
    exact initial _ _ _ _ _ (by omega)
  refine ⟨fun i l => h _ (by omega),?_⟩
  intro s l
  simp only [Bridge.pair,Bridge.east,shift]
  exact Prod.ext (h.after s _ (by omega)) (h.after s _ (by omega))

theorem coincide (t : Nat) : displacement (t+44) 1=displacement t 0 := by
  rw [displacement,displacement,Bridge.Bank.Shield.firstRank,Bridge.Bank.Shield.secondRank]
  omega

theorem unshift (t : Nat) (a b : Bool) :
    shift (row t a b) (displacement t 0)=arm a b := by
  funext j
  rw [row,shift,shift,show -displacement t 0+(displacement t 0+j)=j by omega]

theorem sharp (t : Nat) (q r : Bool) :
    ∃a b : Bool,
      installed (shift (row t a b) (displacement t 0)) t 0 empty q ∧
      pair (shift (row t a b) (displacement (t+44) 1)) (t+44) (!q) r := by
  have f : Bridge.Bank.Relay.supplied arm 0 := armed
  obtain ⟨a,b,i,j⟩ := Bridge.Bank.Relay.covers f t q (r ^^ q ^^ polarity t)
  have g := after (armed a b) t
  rw [Bridge.Bank.get,Bridge.Bank.get,Bridge.Bank.Shield.firstRank,
    Bridge.Bank.Shield.secondRank,show (↑(30:Nat):Int)=30 by decide,
    show (↑(118:Nat):Int)=118 by decide,i,j,Nat.zero_add] at g
  have z := both g
  rw [show ∀a b c : Bool,(a ^^ b ^^ c ^^ b ^^ c)=a by decide] at z
  refine ⟨a,b,?_⟩
  rw [coincide,unshift]
  exact z

end Rule30.WriteChain.Bank.Window
