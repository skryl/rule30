import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRelayChain

/-! XOR every entry of a finite truth table. Odd parity forces sensitivity to each input with the other inputs held fixed. -/
namespace Rule30.WriteChain.Bank.Degree
open Carrier (Agree ray)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (slot record)
open Plan.Packed (ones ones_bit)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

abbrev Word := Nat → Bool
abbrev Table := Word → Bool

def parity : Nat → Table → Bool
  | 0,f => f (fun _ => false)
  | n+1,f => parity n (fun w => f (slot w n false) ^^ f (slot w n true))

def sameExcept (n j : Nat) (w z : Word) :=
  ∀i,i<n → i≠j → w i=z i

def essential (n j : Nat) (f : Table) :=
  ∃w z : Word,sameExcept n j w z ∧ w j≠z j ∧ f w≠f z

theorem someInput (n : Nat) (f : Table) (h : parity n f=true) : ∃w,f w=true := by
  induction n generalizing f with
  | zero => exact ⟨_,h⟩
  | succ n ih =>
    rw [parity] at h
    obtain ⟨w,a⟩ := ih _ h
    cases e : f (slot w n false) with
    | true => exact ⟨_,e⟩
    | false =>
      rw [e,Bool.false_xor] at a
      exact ⟨_,a⟩

theorem each (n : Nat) (f : Table) (h : parity n f=true) (j : Nat) (l : j<n) :
    essential n j f := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    rw [parity] at h
    by_cases e : j=n
    · subst j
      obtain ⟨w,a⟩ := someInput _ _ h
      refine ⟨slot w n false,slot w n true,?_,?_,?_⟩
      · intro i b c
        simp only [slot,if_pos (by omega : i<n)]
      · simp [slot]
      intro b
      rw [b,Bool.xor_self] at a
      contradiction
    obtain ⟨w,z,a,b,c⟩ := ih _ h (by omega)
    have g : ∃d,f (slot w n d)≠f (slot z n d) := by
      apply Classical.byContradiction
      intro r
      have u (d : Bool) : f (slot w n d)=f (slot z n d) :=
        Classical.byContradiction fun m => r ⟨d,m⟩
      exact c (by dsimp only;rw [u,u])
    obtain ⟨d,m⟩ := g
    refine ⟨slot w n d,slot z n d,?_,?_,m⟩
    · intro i _ p
      unfold slot
      split
      · exact a _ (by assumption) p
      rfl
    simpa only [slot,if_pos (by omega : j<n)] using b

end Rule30.WriteChain.Bank.Degree
