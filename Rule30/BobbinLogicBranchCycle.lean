import Rule30.BobbinLogicBranchNode
import Rule30.BobbinLogicAffinePower

/-! The word 0314 visits twenty-five different three-digit prefixes
before returning to 002. Its returned action below 002 has precisely
the same signature as 0314. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Branch
open Action (act below rep)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

def base : Tape := [0,3,1,4]
def port : Tape := [0,0,2]

theorem returnAt : act (rep base 25) port=port := Affine.three base 0 0 2

theorem signature : Match (below (rep base 25) port) base := by
  unfold Match
  decide +kernel

theorem visit (j : Fin 24) : act (rep base (j.val+1)) port≠port := by
  decide +revert +kernel

end Rule30.ForwardLoom.Bobbin.Fifo.Branch
