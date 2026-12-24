import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalStrips

/-! Two local readings select three different physical register
addresses. The readings are ordinary cells of the evolving row.
The first branch needs no assumptions on the second outlet. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal
open Carrier (ray Agree)
open Clock (Root Tap)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

def first (x : Row) := ray x 3 482609

def second (x : Row) := ray x 8 603583

def destination (x : Row) :=
  if first x then (if second x then 645655 else 634886) else 527724

structure Ready (x : Row) : Prop where
  rooted : Root x
  lower : Agree 482608 (ray x 3) (ray (tape early) 3)
  upper : first x=true → Agree 603582 (ray x 8) (ray (tape middle) 8)

theorem through (x y : Row) (i t : Nat)
    (a : Agree (↑i-1) (ray x t) (ray y t)) (b : ray x t i=ray y t i) :
    Agree i (ray x t) (ray y t) := by
  intro j h
  by_cases g : j=↑i
  · exact g ▸ b
  exact a _ (by omega)

theorem firstSignal : first (tape early)=false := by
  change ray (tape early) 3 (↑(482609:Nat))=false
  rw [atRay]
  decide +kernel

theorem secondLow : second (tape middle)=false := by
  change ray (tape middle) 8 (↑(603583:Nat))=false
  rw [atRay]
  decide +kernel

theorem secondHigh : second (tape late)=true := by
  change ray (tape late) 8 (↑(603583:Nat))=true
  rw [atRay]
  decide +kernel

theorem agree : Agree 603582 (ray (tape middle) 8) (ray (tape late) 8) := by
  have h : word middle 8 603583=word late 8 603583 := by decide +kernel
  exact same h

theorem west {x : Row} (a : Root x) (b : Agree 482608 (ray x 3) (ray (tape early) 3))
    (f : first x=false) : Tap x 16 527724 :=
  selects a ⟨3,through x _ 482609 3 b (f.trans firstSignal.symm)⟩ earlyCheck

theorem east {x : Row} (a : Root x) (b : Agree 603582 (ray x 8) (ray (tape middle) 8)) :
    Tap x 16 (if second x then 645655 else 634886) := by
  cases f : second x with
  | false => exact selects a ⟨8,through x _ 603583 8 b (f.trans secondLow.symm)⟩ middleCheck
  | true =>
    have d : Agree 603582 (ray x 8) (ray (tape late) 8) :=
      fun r h => (b _ h).trans (agree _ h)
    exact selects a ⟨8,through x _ 603583 8 d (f.trans secondHigh.symm)⟩ lateCheck

theorem switch {x : Row} (a : Ready x) : Tap x 16 (destination x) := by
  rw [destination]
  split
  · exact east a.rooted (a.upper (by assumption))
  rename_i h
  exact west a.rooted a.lower (by simpa using h)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal
