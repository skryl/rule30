import Rule30.CouplerStripeSelectBankCascadeRanks

/-! Start at the first emission following a trigger. At each
receiver take the first emission strictly after arrival. Ties caused
by a missing emission in an interval are retained. -/
namespace Rule30.WriteChain.Select.Bank.Cascade
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

def length (i j : Nat) := (j-i-5)/2

def sender (i j : Nat) := if (j-i)%2=0 then i+4 else i+3

def flight (x : Row) (s n : Nat) :=
  length (index x s n) (index x s (n+1))

def leave (x : Row) (s t : Nat) : Nat → Nat
  | 0 => first x s 0 t
  | n+1 => first x s (n+1) (leave x s t n+2+flight x s n)

def arrive (x : Row) (s t n : Nat) := leave x s t n+2+flight x s n

def command (x : Row) (s t n : Nat) :=
  ray x (leave x s t n) (index x s n)

variable {x : Row} {s n t u : Nat}

theorem geometry {i j : Nat} (l : i+10≤j) : j=sender i j+2*length i j+2 := by
  unfold sender length
  split <;> omega

theorem launch (h : Loaded x s) (t : Nat) :
    First x (index x s 0) t (leave x s t 0) := earliest h 0 t

theorem after (h : Loaded x s) (t n : Nat) :
    First x (index x s (n+1)) (arrive x s t n) (leave x s t (n+1)) :=
  earliest h _ _

theorem late (h : Loaded x s) (t n : Nat) : t<leave x s t n := by
  induction n with
  | zero => exact (launch h t).1
  | succ n ih =>
    have e := (after h t n).1
    unfold arrive at e
    omega

theorem emitsAt (h : Loaded x s) (t n : Nat) :
    Relay.Fire x (index x s n) (leave x s t n) (command x s t n) := by
  cases n with
  | zero => exact (launch h t).2.1
  | succ n => exact (after h t n).2.1

theorem advance (h : Loaded x s) (l : t≤u) (n : Nat) :
    leave x s t n≤leave x s u n := by
  induction n with
  | zero => exact ordered (launch h _) (launch h _) l
  | succ n ih =>
    exact ordered (after h _ _) (after h _ _) (by unfold arrive;omega)

theorem shift (h : Loaded x s) (l : settledAt x s n≤t) :
    leave x s (t+interval n) n=leave x s t n+interval n := by
  induction n generalizing t with
  | zero => exact repeats h l
  | succ n ih =>
    have b := Nat.le_trans (increasing h (Nat.le_succ n)) l
    have y : leave x s (t+interval (n+1)) n=leave x s t n+interval (n+1) := by
      rw [double,←Nat.add_assoc,ih (by omega),ih b,Nat.add_assoc]
    rw [leave,leave,y,show leave x s t n+interval (n+1)+2+flight x s n=
      leave x s t n+2+flight x s n+interval (n+1) by omega]
    exact repeats h (by have z := late h t n;omega)

theorem opposite (h : Loaded x s) (l : settledAt x s n≤t) :
    command x s (t+interval n) n=(!command x s t n) := by
  have k := late h t n
  unfold settledAt at l
  rw [command,command,shift h l,(engine h n).flips _ (by omega)]

end Rule30.WriteChain.Select.Bank.Cascade
