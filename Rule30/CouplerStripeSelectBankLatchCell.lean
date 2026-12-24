import Rule30.CouplerStripeSelectBankResponseResult

/-! A four-cell readout of one instantaneous row. The three
eastern cells encode the old bit. A disagreement with U enables
the operation. The two data inputs A and U agree on the new value
when equal and otherwise preserve the old bit. -/
namespace Rule30.WriteChain.Select.Bank.Latch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

def raw (y : Row) (j : Int) :=
  y (j+3) || (y (j+2) && y (j+4))

def enabled (y : Row) (j : Int) :=
  (y (j+2) ^^ raw y j)

def pulse (y : Row) (j : Int) :=
  enabled y j && (y j ^^ raw y j)

def majority (a b c : Bool) := if a=b then a else c

def pin (t : Nat) := decide ((t+1)%2=1)

def state (x : Row) (j : Int) (t : Nat) :=
  raw (ray x (t+1)) j ^^ pin t

def request (x : Row) (j : Int) (t : Nat) := enabled (ray x (t+1)) j

def toggle (x : Row) (j : Int) (t : Nat) := pulse (ray x (t+1)) j

def action (x : Row) (j : Int) (t : Nat) :=
  (request x j t,toggle x j t)

theorem vote (y : Row) (j : Int) :
    (raw y j ^^ pulse y j)=majority (y j) (y (j+2)) (raw y j) := by
  unfold pulse enabled
  exact (show ∀a b c : Bool,(c ^^ ((b ^^ c) && (a ^^ c)))=majority a b c by decide) _ _ _

theorem tick (t : Nat) : pin (t+1)=(!pin t) := by
  unfold pin
  by_cases a : (t+1)%2=1
  · rw [decide_eq_true a,decide_eq_false (by omega)]
    rfl
  rw [decide_eq_false a,decide_eq_true (by omega)]
  rfl

theorem even {p : Nat} (t : Nat) (l : p%4=0) : pin (t+p)=pin t := by
  rw [pin,pin,show (t+p+1)%2=(t+1)%2 by omega]

end Rule30.WriteChain.Select.Bank.Latch
