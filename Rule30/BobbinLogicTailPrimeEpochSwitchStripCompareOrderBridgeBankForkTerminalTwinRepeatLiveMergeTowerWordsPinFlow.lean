import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinEcho

/-! Local rigidity for disagreement masks. Suppose the two
left cells of a five-cell window disagree somewhere between
two runs. If each of the last three mask bits survives one
tick and the final bit survives two, the last two cells in
each run take the other run's current values on the next tick. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow
open Carrier (ray)

set_option maxHeartbeats 4000000

theorem rigid : ∀a b c d e u v w y z : Bool,
    let h := localRule a b c
    let i := localRule b c d
    let j := localRule c d e
    let r := localRule u v w
    let s := localRule v w y
    let t := localRule w y z
    (a≠u ∨ b≠v) →
    (h ^^ r)=(c ^^ w) →
    (i ^^ s)=(d ^^ y) →
    (j ^^ t)=(e ^^ z) →
    (localRule h i j ^^ localRule r s t)=(e ^^ z) →
    i=y ∧ j=z ∧ s=d ∧ t=e := by decide +kernel

def mask (x y : Row) (t : Nat) (i : Int) := ray x t i ^^ ray y t i

def steady (x y : Row) (i : Int) (s t : Nat) :=
  ∀u : Nat,s≤u → u≤t → ∀j : Int,i≤j → j≤i+4 → mask x y u j=mask x y s j

variable {x y : Row} {i : Int} {s t u : Nat}

theorem swapped (e : ray x u i≠ray y u i ∨ ray x u (i+1)≠ray y u (i+1))
    (a : mask x y (u+1) (i+2)=mask x y u (i+2))
    (b : mask x y (u+1) (i+3)=mask x y u (i+3))
    (c : mask x y (u+1) (i+4)=mask x y u (i+4))
    (d : mask x y (u+2) (i+4)=mask x y u (i+4)) :
    ray x (u+1) (i+3)=ray y u (i+3) ∧ ray x (u+1) (i+4)=ray y u (i+4) ∧
    ray y (u+1) (i+3)=ray x u (i+3) ∧ ray y (u+1) (i+4)=ray x u (i+4) := by
  simp only [mask,show u+2=u+1+1 by omega,Carrier.advance,show i+2-2=i by omega,
    show i+2-1=i+1 by omega,show i+3-2=i+1 by omega,show i+3-1=i+2 by omega,
    show i+4-2=i+2 by omega,show i+4-1=i+3 by omega] at a b c d ⊢
  exact rigid _ _ _ _ _ _ _ _ _ _ e a b c d

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow
