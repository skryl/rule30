import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowFrequent

/-! One literal change to the data pin computes opposite
AND results. The two runs still differ at the memory on
every tick after the first restore, including ticks outside
the sampling schedule. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow
open Carrier (ray Agree)

def drive (o : Bool) (y : Row) (b : Bool) := send o true b y

variable (o : Bool) (y : Row)

theorem input (i : Int) (r : i≠↑(upper o)-1) :
    drive o y false i=drive o y true i := by
  by_cases f : i=upper o
  · subst i
    rw [drive,drive,(Pin.pins _ _ _ _).1,(Pin.pins _ _ _ _).1]
  rw [drive,drive,other o true false y i f r,other o true true y i f r]

theorem earlierCells (t : Nat) (l : 32≤t) :
    Agree 58286 (ray (drive o y false) t) (ray (drive o y true) t) := by
  have e : Agree 58286 (ray (drive o y false) 32) (ray (drive o y true) 32) := by
    intro i r
    by_cases a : i≤58272
    · exact ((Pin.source o true false y).after 32 i a).trans
        ((Pin.source o true true y).after 32 i a).symm
    rw [drive,drive,Pin.launch _ _ _ _ _ (by omega) (by omega),
      Pin.launch _ _ _ _ _ (by omega) (by omega),
      ←samePrefix _ _ r,←samePrefix _ _ r]
  rw [show t=32+(t-32) by omega,Carrier.add,Carrier.add]
  exact e.after _

theorem opposite (t : Nat) (l : 32≤t) :
    ray (drive o y false) t 58287≠ray (drive o y true) t 58287 := by
  intro bad
  have h : Agree 58287 (ray (drive o y false) t) (ray (drive o y true) t) := by
    intro i r
    by_cases a : i=58287
    · subst i;exact bad
    exact earlierCells o y t l i (by omega)
  have b : t≤span*(t+1) := by
    have g := Nat.mul_le_mul_right (t+1) (show 1≤span from positive)
    omega
  have f : board (drive o y false) (t+1) 58287=board (drive o y true) (t+1) 58287 := by
    have r := h.after (span*(t+1)-t) 58287 (Int.le_refl _)
    rwa [←Carrier.add,←Carrier.add,Nat.add_sub_of_le b] at r
  rw [drive,drive,Pin.control,Pin.control,computed,computed] at f
  simp [Live.stored] at f

theorem reference (t : Nat) (l : 32≤t) :
    Agree 58287 (ray (drive o y false) t) (ray (four false false true true y) t) := by
  have e : Agree 58287 (ray (drive o y false) 32) (ray (Live.pins true true y) 32) := by
    intro i r
    by_cases a : i≤58272
    · exact (Pin.source o true false y).after 32 i a
    exact (Pin.launch o true false y i (by omega) r).trans
      (Live.launch true true y i (by omega) r).symm
  rw [sameInitial,show t=32+(t-32) by omega,Carrier.add,Carrier.add]
  exact e.after _

theorem source : Source (drive o y false) (drive o y true) 58287 span span := by
  have s : 32≤span := by decide
  refine ⟨fun t l => opposite o y t (by omega),?_⟩
  intro t l
  rw [show 2*span=half by unfold half;omega,reference _ _ _ (by omega) _ (by decide),
    reference _ _ t (by omega) _ (by decide),Merge.flip _ _ _ _ _ _ l]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow
