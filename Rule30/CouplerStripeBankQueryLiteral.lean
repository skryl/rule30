import Rule30.CouplerStripeBankQueryReturn

/-! Three independent literal sites at any register. All other initial cells, including the finite presentation of the lower word, may be prepared before the three choices. -/
namespace Rule30.WriteChain.Bank.Query
open Carrier (ray Agree)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (record)
set_option Elab.async false
set_option maxRecDepth 4200
set_option maxHeartbeats 1000000

variable {x : Row} {t n : Nat} {w : Nat → Bool} {a h b : Bool}

def lit (n : Nat) (w : Nat → Bool) (a h b : Bool) : Row := fun i =>
  if i≤↑(tap n)-3 then ray seed (phase 0 n w) i
  else if i=↑(tap n)-2 then a else if i=↑(tap n)-1 then h else if i=tap n then b else false

theorem finite (n : Nat) (w : Nat → Bool) (a h b : Bool) :
    (∀i : Int,i≤0 → lit n w a h b i=Carrier.background i) ∧
    (∀i : Int,↑(tap n)<i → lit n w a h b i=false) := by
  have m := room n
  constructor
  · intro i l
    rw [lit,if_pos (by omega),defect.1.after _ _ l,Strip.Head.Train.Compare.Order.Bridge.Bank.aligned]
    simp [ray,run]
  intro i l
  rw [lit,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem apart (n : Nat) (w : Nat → Bool) (a h b u v z : Bool)
    (i : Int) (l : i≠↑(tap n)-2) (m : i≠↑(tap n)-1) (k : i≠↑(tap n)) :
    lit n w a h b i=lit n w u v z i := by
  simp [lit,l,m,k]

theorem literal (n : Nat) (w : Nat → Bool) (a h b : Bool) :
    At (lit n w a h b) 0 n w a h b := by
  have f : ray (lit n w a h b) 0=lit n w a h b := by funext i;simp [ray,run]
  constructor
  · rw [f]
    exact fun _ l => if_pos l
  · rw [f,lit,if_neg (by omega),if_pos rfl]
  · rw [f,lit,if_neg (by omega),if_neg (by omega),if_pos rfl]
  rw [f,lit,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos rfl]

theorem sameRow (c : At x t n w a h b) :
    ray x t (↑(tap n)-3)=Degree.delta t n 0 1 w := by
  rw [c.past _ (by omega),Degree.pin]
  exact adjacent (access t n w 0) (access t n w 1)

theorem flag (c : At x t n w a false b) :
    ray x (t+1) (↑(tap n)-1)=(Degree.delta t n 0 1 w ^^ a) := by
  rw [Carrier.advance,show (↑(tap n):Int)-1-2=↑(tap n)-3 by omega,
    show (↑(tap n):Int)-1-1=↑(tap n)-2 by omega,sameRow c,c.ask,c.gate,localRule,Bool.or_false]

end Rule30.WriteChain.Bank.Query
