import Rule30.CouplerStripeSelectBankDispatchView

/-! Invert the staggered command word using only the bits
strictly below the one being recovered. This gives a common fixed
Boolean transition table for each rank. -/
namespace Rule30.WriteChain.Select.Bank.Dispatch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Rule30.WriteChain.Bank.Degree (Word relabel)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (slot)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Projection (correction)

attribute [local irreducible] Carrier.ray adjustment correction key

def decode (v : Word) : Nat → Word
  | 0 => fun _ => false
  | n+1 =>
    let w := decode v n
    slot w n (v n ^^ key n w)

def changeAt (i : Nat) (w : Word) :=
  key i w ^^ correction 3 i w 4 ^^ key i (relabel 3 4 w)

def update (i : Nat) (v : Word) := changeAt i (decode v i)

variable {i n : Nat} {w v z : Word}

theorem decodes (e : ∀i,i<n → v i=view w i) (a : i<n) : decode v n i=w i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have y (j : Nat) (l : j<n) : decode v n j=w j :=
      ih (fun _ b => e _ (by omega)) l
    rw [decode,slot]
    by_cases b : i<n
    · rw [if_pos b]
      exact y _ b
    rw [if_neg b,show i=n by omega,e n (by omega),view,fixedKey y,
      Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem changeOnly (e : ∀j,j<i → w j=z j) :
    changeAt i w=changeAt i z := by
  have k (j : Nat) (l : j<i) : relabel 3 4 w j=relabel 3 4 z j := by
    rw [relabel,relabel,e j l,
      Strip.Head.Train.Compare.Order.Bridge.Bank.Projection.depends (w:=w) (z:=z)
        (fun k b => e k (by omega))]
  rw [changeAt,changeAt,fixedKey e,
    Strip.Head.Train.Compare.Order.Bridge.Bank.Projection.depends e,fixedKey k]

theorem applies (e : ∀j,j<i → v j=view w j) : update i v=changeAt i w :=
  changeOnly (fun _ b => decodes e b)

theorem fixed (e : ∀j,j<i → v j=z j) : update i v=update i z := by
  have c : decode v i=decode z i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [decode,decode,e i (by omega),ih (fun _ l => e _ (by omega))]
  rw [update,update,c]

end Rule30.WriteChain.Select.Bank.Dispatch
