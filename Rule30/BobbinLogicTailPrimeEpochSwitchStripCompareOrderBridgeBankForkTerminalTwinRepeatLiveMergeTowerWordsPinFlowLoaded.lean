import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowControl

/-! Any individual loaded bit can also serve as the permanent
source of the comparison. The two rows differ initially only
at that bit and all lower cells always agree. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow
open Carrier (ray Agree)
open Rule30.WriteChain.Bank.Degree (Word)

def change (m : Nat) (w : Word) (n : Nat) (b : Bool) :=
  put (loaded m w) (slot n) b

variable {m n : Nat} (w : Word)

theorem isolated (m n : Nat) (i : Int) (g : i≠↑(slot n)) :
    change m w n false i=change m w n true i := by
  rw [change,change,put,put,if_neg g,if_neg g]

theorem value (l : n<m) (b : Bool) (t : Nat) :
    ray (change m w n b) t (slot n)=(phase (loaded m w) (slot n) t ^^ b) := by
  rw [change,quietBit (silent m w n l),phase,Bool.xor_assoc]

theorem flip (l : n<m) (t : Nat) :
    ray (loaded m w) (t+2*width half n) (slot n)=(!ray (loaded m w) t (slot n)) := by
  have h : age seed half (n+1)≤chosen seed half (m+1) span (inputs w)+t :=
    Nat.le_trans (mature base (by omega)) (Nat.le_trans (Nat.le_add_right _ span)
      (Nat.le_trans (Words.later _ _ _ _ _) (Nat.le_add_right _ _)))
  rw [loaded,Order.translate,Order.translate,Order.shift,Order.shift,load,
    ←Carrier.add,←Carrier.add,show (-58287:Int)+↑(slot n)=↑(rank seed half (n+1)) by
      unfold slot;omega,←Nat.add_assoc,show 2*width half n=width half (n+1) by rw [double];omega]
  exact doubled base _ h

theorem direct (l : n<m) :
    Source (change m w n false) (change m w n true) (slot n) 0 (width half n) := by
  constructor
  · intro t _
    rw [value w l,value w l]
    simp
  intro t _
  rw [value w l,value w l,phase,phase,flip w l]
  exact (show ∀a b : Bool,((!a) ^^ b ^^ false)=(!(a ^^ b ^^ false)) by decide) _ _

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow
