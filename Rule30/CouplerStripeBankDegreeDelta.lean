import Rule30.CouplerStripeBankDegreeDial
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankProjection

/-! The net change of a physical register in any four consecutive ticks is odd over the complete lower truth table. Both the word and the old target are arbitrary. -/
namespace Rule30.WriteChain.Bank.Degree
open Carrier (Agree ray)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (slot record)
open Plan.Packed (ones ones_bit)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def bit (i v : Nat) := ray seed v (tap i)

def delta (t i u k : Nat) (w : Word) :=
  bit i (phase t i w+u) ^^ bit i (phase t i w+u+k)

theorem lowerOnly {t i u k : Nat} {w z : Word} (e : ∀j : Nat,j<i → w j=z j) :
    delta t i u k w=delta t i u k z := by
  unfold delta phase
  rw [dependsOn _ _ _ _ i e]

theorem old (t i u k : Nat) (w : Word) :
    delta t i u k w=(Projection.correction t i w u ^^ Projection.correction t i w (u+k)) := by
  rw [delta,bit,bit,Projection.correction,Projection.correction,Nat.add_assoc]
  exact (show ∀a b c : Bool,(b ^^ c)=((a ^^ b) ^^ (a ^^ c)) by decide) _ _ _

theorem elapsed {x : Row} {t i m : Nat} {w : Word} {q : Bool}
    (h : installed x t m w q) (l : i≤m) (u k : Nat) :
    ray x (t+u+k) (tap i)=(ray x (t+u) (tap i) ^^ delta t i u k w) := by
  rw [Nat.add_assoc,Projection.simultaneous h l (u+k),Projection.simultaneous h l u,old]
  exact (show ∀a b c : Bool,(a ^^ c)=((a ^^ b) ^^ (b ^^ c)) by decide) _ _ _

theorem complete (t i u : Nat) : parity i (delta t i u 4)=true := by
  have h := telescope seed (base t i) i (fun s => bit i (s+u))
  have l : ready seed i≤base t i+u := by unfold base;omega
  have v : bit i (base t i+u+span i)=(!bit i (base t i+u)) := (clock defect i).flip _ l
  simp only [show ∀s : Nat,s+4+u=s+u+4 from fun _ => by omega,
    show base t i+span i+u=base t i+u+span i by omega,v] at h
  exact h.trans ((show ∀q : Bool,(q ^^ !q)=true by decide) _)

end Rule30.WriteChain.Bank.Degree
