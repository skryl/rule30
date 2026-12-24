import Rule30.CouplerStripeBridgeCrossing

/-! The first two writes on the strands give the physical branch
bits already used by the controller. The second write reappears
unchanged at the switch pin even on the longer first branch. -/
namespace Rule30.WriteChain.Bridge
open Strip (stripe high low alternating)
open Halo (Start Rim Near Mark Span)
open Abacus
open Forge (focus)
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

private theorem low :
    ∀r : Fin 8,(view r 2).testBit 4=digit r.val ∧ (view r 4).testBit 7=carry r :=
  by decide +kernel

theorem starts : tick 0=1 ∧ atSite 0=3 ∧ tick 1=3 ∧ atSite 1=6 := by
  simp [tick,atSite,lane,firstTwo]

theorem firstWrites {x : Row} {n a b : Nat} (h : Loaded x n a b) :
    let y := focus x b
    result y 0=digit (a+b) ∧ result y 1=carry (octet (a+b)) := by
  have z := low (octet (a+b))
  have c := h.window
  unfold stage at c
  dsimp only [result,focus]
  rw [Forge.shifted,Forge.shifted,Forge.shift,Forge.shift,starts.1,
    starts.2.1,starts.2.2.1,starts.2.2.2,
    show port b+(3+1)=2*↑(head b)+↑(4:Nat) by unfold port;omega,
    show port b+(6+1)=2*↑(head b)+↑(7:Nat) by unfold port;omega,
    c 2 4 (by decide),c 4 7 (by decide),z.1,z.2,Abacus.parity]
  exact ⟨rfl,rfl⟩

def waitFor (q : Bool) := if q then 8 else 4
def Uses (y : Row) :=
  Duplex.Wait y 0 (waitFor (result y 0)) ∧
  stage (run y (waitFor (result y 0))) 0 7=result y 1 ∧
  Duplex.Wait (run y (waitFor (result y 0))) 1 (again (result y 1))

theorem controls {x : Row} {n a b : Nat} (h : Loaded x n a b) :
    Uses (focus x b) := by
  have c := Forge.atContact h
  obtain ⟨u,v⟩ := firstWrites h
  have p : waitFor (result (focus x b) 0)=pause (octet (a+b)) := by
    rw [waitFor,u,pause,Abacus.parity]
  have q : stage (run (focus x b) (pause (octet (a+b)))) 0 7=result (focus x b) 1 := by
    rw [c.latch,v,complement]
  rw [Uses,p]
  refine ⟨c.first,q,?_⟩
  rw [←q]
  exact c.switch

end Rule30.WriteChain.Bridge
