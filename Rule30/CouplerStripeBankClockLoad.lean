import Rule30.CouplerStripeBankClockRow

/-! Load n+1 independent bits in a finite patch. All bits appear at literal taps from tick zero. No rank beyond the ones loaded has to be located by the encoder. -/
namespace Rule30.WriteChain.Bank.ClockLoad
open Carrier (Agree ray background)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Degree (Word Table atWord observe block)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def startAt (n : Nat) := ready seed n+span n+4
def date (n : Nat) (w : Word) := atWord seed (startAt n) (n+1) w
def encode (n : Nat) (w : Word) := slice (date n w)
def bound (n : Nat) := 2*(startAt n+span (n+1))

theorem congruent (n : Nat) (w : Word) : date n w%4=0 := by
  rw [date,atWord,startAt,ready,span,←Nat.mul_assoc,Nat.mul_comm _ 4,Nat.mul_assoc]
  omega

theorem placed (n : Nat) (w : Word) :
    ready seed n+span n+1≤date n w ∧ 2*date n w<bound n := by
  have b := size seed (startAt n) w (n+1)
  rw [date,atWord,bound,show span (n+1)=4*2^(n+1) by rfl]
  have r : ready seed n+span n+1≤startAt n := by unfold startAt;omega
  omega

theorem outside (n : Nat) (w : Word) :
    Agree 0 (encode n w) background ∧
    ∀j : Int,↑(bound n)≤j → encode n w j=false := by
  have a := (placed n w).2
  exact ⟨(seedLike (congruent n w)).1,fun j l => bare _ _ (by omega)⟩

theorem assigned (n : Nat) (w : Word) (i : Nat) (l : i≤n) :
    encode n w (tap i)=w i := by
  have a : ready seed n≤startAt n := by unfold startAt;omega
  have v := set defect _ w n a
  let u := atWord seed (startAt n) n w
  have g : ready seed n≤u := Nat.le_trans a (Nat.le_add_right _ _)
  rw [encode,slice,date,atWord,dial,Carrier.sample_eq]
  rcases Nat.eq_or_lt_of_le l with rfl|p
  · split
    · exact (by assumption : ray seed u (rank seed _) = w _)
    rename_i e
    rw [Nat.mul_add,←Nat.add_assoc,←span]
    exact ((clock defect _).flip _ g).trans
      ((show ∀r s : Bool,r≠s → (!r)=s by decide) _ _ e)
  split
  · exact v i p
  rw [Nat.mul_add,←Nat.add_assoc,←span]
  have b : tap i<tap n := taller defect p
  exact ((clock defect n).prior.later g _ (by unfold tap at *;omega)).trans (v i p)

theorem position (m n : Nat) (w : Word) : rank (encode n w) m=tap m :=
  shared (congruent _ _) m

theorem identity (m n : Nat) (w : Word) : dest (encode n w) 0 m=tap m := by
  rw [dest,later,show ray (encode n w) (4*0)=encode n w by funext j;simp [ray,Rule30.run]]
  exact position m n w

end Rule30.WriteChain.Bank.ClockLoad
