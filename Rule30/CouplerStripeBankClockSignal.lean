import Rule30.CouplerStripeBankClockInput
import Rule30.CouplerStripeBankClockGate
import Rule30.CouplerStripeQuartetSignalResult

/-! The unguarded controller eight cells past every higher tap is at a common address with a common settling time. Its repeated decisions distinguish every pair of independent words, including at ranks above the last assigned bit. -/
namespace Rule30.WriteChain.Bank.ClockLoad
open Carrier (Agree ray background)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Degree (Word Table atWord observe block)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

open Quartet (Retains Split Same)

def threshold (m : Nat) := ready seed m+span m+1+Quartet.setupTime (span m)

theorem horizon (n m : Nat) (w z : Word) :
    Quartet.Signal.ready (encode n w) (encode n z) 0 0 m=threshold m := by
  rw [Quartet.Signal.ready,Quartet.time,Quartet.time,(uniformTiming n m w).2,
    (uniformTiming n m z).2,Nat.sub_zero,threshold]
  omega

variable {n m u : Nat} {w z : Word}

theorem diverge (l : n≤m) (d : ∃j : Nat,j≤n ∧ w j≠z j) (a : threshold m≤u) :
    let x := encode n w
    let y := encode n z
    ∃i : Nat,u≤i ∧ i<u+2*span m ∧
      Split x y (tap m) (tap m) i i ∧
      (Retains x (tap m) (i+1) ↔ ¬Retains y (tap m) (i+1)) := by
  have p : ¬Same n w z (w n) (z n) := by
    obtain ⟨j,b,e⟩ := d
    intro h
    rcases Nat.eq_or_lt_of_le b with rfl|v
    · exact e h.1
    exact e (h.2 j v)
  have g := Quartet.Signal.every (installedAt n w) (installedAt n z) l p
  rw [Quartet.Signal.Separates,identity,identity] at g
  have v := g u (by rwa [horizon])
  simpa only [Nat.zero_add] using v

theorem programs (l : n≤m) (d : ∃j : Nat,j≤n ∧ w j≠z j) (a : threshold m≤u) :
    let x := encode n w
    let y := encode n z
    ∃i : Nat,u≤i ∧ i<u+2*span m ∧
      Quartet.target x (tap m) i=Quartet.target y (tap m) i ∧
      Quartet.word x (tap m) i≠Quartet.word y (tap m) i ∧
      Quartet.target x (tap m) (i+1)≠Quartet.target y (tap m) (i+1) ∧
      (Retains x (tap m) (i+1) ↔ ¬Retains y (tap m) (i+1)) ∧
      Quartet.memory x (tap m) (i+2)=
        Quartet.operation x (tap m) (i+1) (Quartet.memory x (tap m) (i+1)) ∧
      Quartet.memory y (tap m) (i+2)=
        Quartet.operation y (tap m) (i+1) (Quartet.memory y (tap m) (i+1)) := by
  obtain ⟨i,b,c,⟨v,f,g⟩,e⟩ := diverge l d a
  exact ⟨i,b,c,v,f,g,e,Quartet.uses _ _ _,Quartet.uses _ _ _⟩

end Rule30.WriteChain.Bank.ClockLoad
