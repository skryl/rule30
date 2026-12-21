import Rule30.LampStopCarrier29RimQuarterDuetBridgeAddressBoard
import Rule30.LampStopCarrier29RimQuarterDuetBridgePalette

/-! Every appointed address works between periodic tails. For a
fixed input capacity and program there are also arbitrarily high
addresses with one common pair of periodic backgrounds in absolute
phase. Existence of this subfamily does not provide a small compiler. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge.Address
def cutoff (p : Route) (u : List Bool) := ray 2 p+Rule30.Counter.tap u.length

theorem cleared (K : Nat) (p : Route) (u : List Bool) :
    ∀j< -↑(cutoff p u),frame (board K p u []) (time K p) j=false := by
  intro j l
  have a := (installed p u (show [].length≤K from Nat.zero_le _)).root
  have h := a.blank (j+↑(cutoff p u)) (by omega)
  rw [view,cutoff,Int.add_sub_cancel] at h
  exact h

def Bound (K : Nat) (p : Route) (u : List Bool) (k q : Nat) :=
  ∃d : Nat,∀w : List Bool,w.length≤K →
    (∀j≥d,board K p u w (-↑j)=q.testBit (j%k)) ∧
    ∀i : Int,19+↑(715*(16*K):Nat)≤i → board K p u w i=Wall.eastern (16*K) i

theorem allInputs {K k q : Nat} {p : Route} {u : List Bool}
    (a : Palette.Pattern (board K p u []) k q) : Bound K p u k q := by
  obtain ⟨d,h⟩ := a
  refine ⟨d+2,fun w l => ⟨?_,east p u l⟩⟩
  intro j b
  exact (common K p u w [] _ (by omega)).trans (h _ (by omega))

theorem backgrounds (K : Nat) (p : Route) (u : List Bool) :
    ∃k,0<k ∧ k≤2^(2*time K p) ∧ ∃q<2^k,Bound K p u k q := by
  obtain ⟨k,l,h,q,b,e⟩ := Palette.options (cleared K p u)
  exact ⟨k,l,h,q,b,allInputs e⟩

theorem uniform (K : Nat) (p : Route) (U : Nat → List Bool)
    (l : ∀j,(U j).length=j) :
    ∃k q,0<k ∧ k≤2^(2*time K p) ∧ q<2^k ∧
      ∀m,∃u : List Bool,m≤u.length ∧ Bound K p u k q := by
  have h (j : Nat) : ∃n : Nat,∀i< -↑n,frame (board K p (U j) []) (time K p) i=false :=
    ⟨_,cleared K p (U j)⟩
  obtain ⟨k,q,a,b,c,e⟩ := Palette.uniform (x:=fun j => board K p (U j) []) h
  refine ⟨k,q,a,b,c,fun m => ?_⟩
  obtain ⟨j,d,g⟩ := e m
  exact ⟨U j,by rw [l];exact d,allInputs g⟩

end Adjust.Quarter.Duet.Bridge.Address
end Rule30.LampStop.Carrier29.Rim
