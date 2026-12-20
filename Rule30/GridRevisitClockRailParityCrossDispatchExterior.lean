import Rule30.GridRevisitClockRailParityCrossDispatchWrite
import Rule30.BobbinRelayRailTwinStageRaceOpposedPhysical

/-!
Align the input-dependent head so all initial counts share exactly the
same western stock from site zero. Every ultimately periodic stream has
a fixed periodic left exterior, and the right side is blank past the input.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity.Cross.Register
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option Elab.async false
open Opposed (Joint)

namespace Dispatch

def initial (f : Program) (j : Nat) := Opposed.shift (row (start f j)) (cut j)
def physical (f : Program) (j k : Nat) := site f j k+↑(cut j)

variable {f : Program} {m p j k : Nat}

theorem blank (f : Program) (j : Nat) (i : Int) (h : ↑(cut j)<i) :
    initial f j i=false := by
  rw [initial,Opposed.shift,RingScan.row,if_pos (by omega)]

theorem common (f : Program) (j i : Nat) : initial f j (-↑i)=load f 0 i := by
  rw [initial,Opposed.shift,RingScan.row,if_neg (by omega),
    show (-(-↑i-↑(cut j):Int)).toNat=cut j+i by omega]
  exact congrFun (installed j (load f 0)).2 i

theorem exterior (pos : 0<p) (cycle : ∀i,f (m+p+i)=f (m+i)) :
    ∃b q : Nat,0<q ∧ ∀j i : Nat,b≤i → initial f j (-↑(i+q))=initial f j (-↑i) := by
  obtain ⟨b,q,hq,_,r⟩ := period pos cycle
  refine ⟨width f 0 m+2*cost f 0 m+b,q,hq,?_⟩
  intro j i hi
  let z := i-width f 0 m
  have l : 2*cost f 0 m+b≤z := by unfold z;omega
  rw [common,common,show i=width f 0 m+z by unfold z;omega,Nat.add_assoc,
    distance _ _ _ _ (by omega),distance _ _ _ _ (by omega),Nat.zero_add]
  exact Rec.window _ _ _ _ (by omega) (fun u _ e => r _ (by omega))

theorem read (v : Legal f j k) :
    Rule30.run (initial f j) (clock f j k) (physical f j k)=(stateAt f j k != 0) := by
  rw [initial,physical,Opposed.shifted,Int.add_sub_cancel]
  exact probe v

theorem active (v : Legal f j k) {a b : Nat} (z : f k=.reload a b) :
    let u := Rule30.run (initial f j) (clock f j k) (physical f j k)
    Rule30.run (initial f j) (clock f j (k+1)) (physical f j (k+1))=
      (Select.result a b u != 0) := by
  dsimp only
  rw [initial,physical,physical,Opposed.shifted,Int.add_sub_cancel,
    Opposed.shifted,Int.add_sub_cancel]
  exact (reload v z).2.2

end Dispatch

end Rule30.Grid.Revisit.ClockRail.Parity.Cross.Register
