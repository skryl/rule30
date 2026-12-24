import Rule30.CouplerStripeBankWindowErase

/-! Compute the recurring sign explicitly. At dates one modulo four the later bit is the ordinary XOR of both earlier bits. -/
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

def ref := pins true false

def lo (u : Nat) := ray ref u 30
def hi (u : Nat) := ray ref u 118

theorem again (t : Nat) :
    hi (t+4)=(hi t ^^ lo t ^^ jump t false false) ∧
    lo (t+4)=(!lo t) ∧ hi (t+8)=(!hi t) := by
  have h : pair ref 0 true false := selected false
  have a := add (after h t)
  have b := Bridge.Bank.flips (both h).1 t
  have c := Bridge.Bank.flips (show installed ref 0 1 (slot empty 0 true) false from h) t
  simp only [Bridge.Bank.get,Bridge.Bank.Shield.firstRank,Bridge.Bank.Shield.secondRank,
    Nat.zero_add,show span 0=4 by rfl,show span 1=8 by rfl] at a b c
  exact ⟨a,b,c⟩

theorem repeats (t : Nat) : polarity (t+4)=polarity t := by
  obtain ⟨a,b,c⟩ := again t
  have e := (again (t+4)).1
  rw [show t+4+4=t+8 by omega,a,b,c] at e
  exact (show ∀u v f g : Bool,(!u)=(u ^^ v ^^ f ^^ !v ^^ g) → (!g)=(!f) by decide)
    _ _ _ _ e

def sample (t j : Nat) :=
  (Packet.evolve (bits true false) t).testBit (j-1-2*t)

theorem reading {t j : Nat} (a : 2*t<j) (b : j≤119) :
    ray ref t j=sample t j := by
  have f := (word true false).after t (m:=119-2*t) (by omega)
  rw [sample,f _ (by omega),ref,ray,show 1+↑t+↑(j-1-2*t:Nat)=(↑j:Int)-↑t by omega]

theorem initialPhase (t : Nat) (l : t<4) : polarity t=decide (t≠1) := by
  have e := (again t).1
  have a : hi (t+4)=sample (t+4) 118 := reading (j:=118) (by omega) (by decide)
  have b : hi t=sample t 118 := reading (j:=118) (by omega) (by decide)
  have c : lo t=sample t 30 := reading (j:=30) (by omega) (by decide)
  rw [a,b,c] at e
  have v : ∀i : Fin 4,∀q : Bool,
      sample (i.val+4) 118=(sample i.val 118 ^^ sample i.val 30 ^^ q) →
      (!q)=decide (i.val≠1) := by decide +kernel
  exact v ⟨t,l⟩ _ e

theorem sign (t : Nat) : polarity t=decide (t%4≠1) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases l : t<4
    · rw [initialPhase t l,Nat.mod_eq_of_lt l]
    rw [show t=t-4+4 by omega,repeats,ih _ (by omega),Nat.add_mod_right]

end Rule30.WriteChain.Bank.Window
