import Rule30.CouplerStripeBankDegreeMachine

/-! For an arbitrary width n+1 and an arbitrary date, all entries of the physical truth table occur across one fixed family of preparations. The target can be preset freely in each comparison. -/
namespace Rule30.WriteChain.Bank.Degree
open Carrier (Agree ray)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (slot record)
open Plan.Packed (ones ones_bit)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def caseRow (n t : Nat) (w : Word) := prepare n (initial 0 t w (n+1))

def executes (n t : Nat) (w : Word) (x : Row) :=
  (∀i : Nat,i≤n → ray x t (tap i)=w i) ∧
  (∀i : Nat,i≤n → ray x t (↑(tap i)-1)=false ∧
    ray x t (↑(tap i)-2)=delta t i 0 1 w ∧
    ray x (t+1) (tap i)=(w i ^^ delta t i 0 1 w)) ∧
  ∀k i : Nat,i≤n → ray x (t+k) (tap i)=(w i ^^ delta t i 0 k w)

theorem realizeAt (n t : Nat) (w : Word) : executes n t w (caseRow n t w) := by
  have a := realize (start n) t w
  rw [Nat.zero_add] at a
  have g (i : Nat) (l : i≤n) : ray (caseRow n t w) t (tap i)=w i := by
    rcases Nat.eq_or_lt_of_le l with rfl|v
    · exact a.2.1
    exact lower a _ v
  have h : installed (caseRow n t w) t n w (w n) := a
  refine ⟨g,?_,?_⟩
  · intro i l
    have f := write h l
    rw [g i l] at f
    exact f
  intro k i l
  have e := elapsed h l 0 k
  simpa only [Nat.add_zero,g i l] using e

theorem distinction {n i t k : Nat} (l : i<n) (b : Bool)
    (p : parity n (delta t n 0 k)=true) :
    ∃w z : Word,
      let x := caseRow n t w
      let y := caseRow n t z
      (∀j : Nat,j<n → j≠i → ray x t (tap j)=ray y t (tap j)) ∧
      ray x t (tap i)≠ray y t (tap i) ∧
      ray x t (tap n)=b ∧ ray y t (tap n)=b ∧
      ray x (t+k) (tap n)≠ray y (t+k) (tap n) := by
  obtain ⟨w,z,h,a,c⟩ := each _ _ p i l
  have g (w : Word) : delta t n 0 k (slot w n b)=delta t n 0 k w :=
    lowerOnly (fun j u => if_pos u)
  have u := realizeAt n t (slot w n b)
  have v := realizeAt n t (slot z n b)
  refine ⟨slot w n b,slot z n b,?_,?_,?_,?_,?_⟩
  · intro j d e
    rw [u.1 j (by omega),v.1 j (by omega)]
    simpa only [slot,if_pos d] using h j d e
  · rw [u.1 i (by omega),v.1 i (by omega)]
    simpa only [slot,if_pos l] using a
  · exact (u.1 _ (Nat.le_refl _)).trans (if_neg (Nat.lt_irrefl _))
  · exact (v.1 _ (Nat.le_refl _)).trans (if_neg (Nat.lt_irrefl _))
  rw [u.2.2 k n (Nat.le_refl _),v.2.2 k n (Nat.le_refl _),g,g]
  simp only [slot,if_neg (Nat.lt_irrefl n)]
  exact (show ∀a b d : Bool,b≠d → (a ^^ b)≠(a ^^ d) by decide) _ _ _ c

end Rule30.WriteChain.Bank.Degree
