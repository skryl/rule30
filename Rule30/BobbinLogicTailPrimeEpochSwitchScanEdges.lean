import Rule30.BobbinLogicTailPrimeEpochSwitchScanMonitor
import Rule30.BobbinLogicTailPrimeEpochSwitchScanFlat

/-! Physical meaning of the joint test for the simultaneous word.
It can inspect the first n pairs and every pair beginning at t-lag,
using only bounded depths behind the light fronts. -/

namespace Rule30.WriteChain.Scan.West

set_option maxHeartbeats 5000000

def baseCut (lag k : Nat) : Int := 2*↑lag-2-↑(5*k:Nat)

def feeds (x : Row) (lag k n : Nat) :=
  fronts x (baseCut lag k) (-1) k (2*n+1)

def fixedEnd (n : Nat) (y : Picture) : Word := fun j =>
  let a := y.2 (2*n+1-(2*j+2))
  (a,y.2 (2*n+1-(2*j+3)) ^^ a)

def movingEnd (y : Picture) : Word := fun j =>
  let a := y.1 (2*j)
  (a,y.1 (2*j+1) ^^ a)

theorem readEnds (rows : Bool → Row) (c : Bool) (lag k n t : Nat) (l : lag≤t) :
    let data := rowWord (ordinary rows 0) c 1 t
    let y := feeds (rows c) lag k n t
    Agree n (fixedEnd n y) data ∧ movingEnd y=fun j => data (t-lag+j) := by
  dsimp only
  constructor
  · intro j hj
    unfold fixedEnd feeds fronts opposite Cascade.frame rowWord cell ordinary
    dsimp only
    rw [show (-1:Int)+↑t-(↑(2*n+1:Nat)-1-↑(2*n+1-(2*j+2):Nat))=
      0+↑t-↑(1+2*j+1:Nat) by omega,
      show (-1:Int)+↑t-(↑(2*n+1:Nat)-1-↑(2*n+1-(2*j+3):Nat))=
      0+↑t-↑(1+2*j+2:Nat) by omega]
  funext j
  unfold movingEnd feeds fronts view Carrier.ray baseCut rowWord cell ordinary
  dsimp only
  rw [show (2*↑lag-2-↑(5*k:Nat):Int)+↑(5*k:Nat)-↑(2*j:Nat)-↑t=
    0+↑t-↑(1+2*(t-lag+j)+1:Nat) by omega,
    show (2*↑lag-2-↑(5*k:Nat):Int)+↑(5*k:Nat)-↑(2*j+1:Nat)-↑t=
    0+↑t-↑(1+2*(t-lag+j)+2:Nat) by omega]

end Rule30.WriteChain.Scan.West
