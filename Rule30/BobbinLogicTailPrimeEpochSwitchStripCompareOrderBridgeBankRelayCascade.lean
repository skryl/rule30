import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRelayUse

/-! Take a visit that writes the second register, and use that
new value together with the remaining first digit at the next
downstream gate. No row is replaced between the two operations. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Relay
open Carrier (ray)

def empty : Nat → Bool := fun _ => false

def contact (t : Nat) (w : Nat → Bool) (k : Nat) := Shield.visit t 0 w (k+1)

def downstream (x : Row) (t : Nat) (w : Nat → Bool) (q : Bool) (k : Nat) :=
  let s := contact t w k
  let a := ray x (s+1) 30
  let b := ray x s 118 ^^ (q ^^ Shield.decision t 0 w)
  ray x (s+1) 118=b ∧
    installed x (s+1) 1 (slot empty 0 a) b ∧
    joint (combine (s+1) 0 empty) ∧ active x (s+1) 0 empty a b

theorem equivalent {x : Row} {t n : Nat} {w z : Nat → Bool} {q : Bool}
    (h : installed x t n w q) (a : ∀i : Nat,i<n → w i=z i) :
    installed x t n z q := by
  have e : phase t n w=phase t n z := by rw [phase,phase,dependsOn _ _ w z n a]
  rw [installed,←e]
  exact h

theorem restart {x : Row} {t u : Nat} {w : Nat → Bool} {q : Bool}
    (h : installed x t 0 w q) (l : t+1641≤u) :
    installed x u 1 (slot empty 0 (ray x u 30)) (ray x u 118) := by
  have a := second h (u:=u-t) (by omega)
  rw [Nat.add_sub_of_le (by omega)] at a
  apply equivalent a
  intro i b
  rw [show i=0 by omega,record,Shield.firstRank,slot,if_neg (by omega)]
  rfl

theorem cascade {x : Row} {t : Nat} {w : Nat → Bool} {q : Bool}
    (h : installed x t 0 w q) (k : Nat) : downstream x t w q k := by
  have f := Shield.firstPair h (k+1)
  change t+1632+8*(k+1)≤contact t w k ∧ _ at f
  have a := restart h (u:=contact t w k+1) (by omega)
  have b : ray x (contact t w k+1) 118=
      (ray x (contact t w k) 118 ^^ (q ^^ Shield.decision t 0 w)) :=
    f.2.2.2.2.1
  rw [b] at a
  exact ⟨b,a,usesBoth _ _ _,use a⟩

theorem fromCounts (a b d k : Nat) :
    downstream (compare a b d 0 empty) (route (clockPort a b) d).time empty
      (decide (a≤b)) k := cascade (compared a b d 0 empty) k

theorem fromPin (d k : Nat) (q : Bool) :
    downstream (deepRow d 0 empty q) (Deep.path Deep.origin d).time empty q k :=
  cascade (recovered d 0 empty q) k

theorem farther (n : Nat) : tap n<Shield.gate n :=
  Nat.lt_trans (Shield.later n) (Nat.lt_succ_self _)

theorem third : 118<Shield.gate 1 :=
  Nat.lt_of_le_of_lt (Nat.le_of_eq Shield.secondRank.symm) (farther 1)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Relay
