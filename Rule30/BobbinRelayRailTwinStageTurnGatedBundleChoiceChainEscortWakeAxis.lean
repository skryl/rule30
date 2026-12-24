import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeStock

/-!
Observe the actual front at every fresh program period. No two starts have the same full eastern continuation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Wake
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

open Tandem (point cost)

variable {M : Machine} {x : Row} {G i k m L : Nat}

def axis (G d i k : Nat) := point G (d*k) (Tandem.cycle G*(d*k)+i)
def row (x : Row) (G d i k : Nat) := Flow.Relay.move x (axis G d i k)
def widthAt (G d m : Nat) := reach (axis G d 0 m).1 (axis G d 0 m).2

theorem present (h : Room M G) (f : Active x M G i) (k : Nat) :
    Active (row x G M.d i k) M G 0 :=
  Tandem.restore (r:=M.d*k) (p:=Tandem.cycle G*(M.d*k)+i) h f
    (by rw [Tandem.cycle,Nat.add_mul];omega) rfl ⟨k,rfl⟩

theorem shift (x : Row) (G d i k m : Nat) :
    row x G d i (k+m)=Flow.Relay.move (row x G d i k) (axis G d 0 m) := by
  rw [row,row,Flow.Relay.joined,axis,axis,axis,Tandem.sum,
    Nat.mul_add d,Nat.mul_add (Tandem.cycle G),Nat.add_zero,show Tandem.cycle G*(d*k)+Tandem.cycle G*(d*m)+i=
      Tandem.cycle G*(d*k)+i+Tandem.cycle G*(d*m) by omega]

theorem cone (h : Room M G) (p : 0<m) :
    0<(axis G M.d 0 m).2 ∧ localStep (axis G M.d 0 m) := by
  refine ⟨Nat.mul_pos (Nat.mul_pos (show 0<181116 by decide) (Balanced.positive h)) (Nat.mul_pos M.pos p),?_⟩
  exact Tandem.localPoint (G:=G) (p:=Tandem.cycle G*(M.d*m)+0) (v:=M.d*m) (u:=M.d*m) (by omega) (by rw [Tandem.cycle,Nat.add_mul];omega)

theorem positive (h : Room M G) (f : Active x M G i) (p : 0<m) (k : Nat) :
    ∃j : Int,408<j ∧ j≤408+↑(widthAt G M.d m) ∧
      row x G M.d i (k+m) j≠row x G M.d i k j := by
  have t := present h f (k+m)
  rw [shift] at t ⊢
  exact raw (marked h (present h f k)) (cone h p).1 (cone h p).2 (left h t (present h f k))

theorem distinct (h : Room M G) (f : Active x M G i) (p : 0<m)
    (v : widthAt G M.d m≤L) (k : Nat) :
    ∃t≤L,sample (row x G M.d i k) (408+L) t≠sample (row x G M.d i (k+m)) (408+L) t := by
  have t := present h f (k+m)
  rw [shift] at t ⊢
  exact pair (marked h (present h f k)) (cone h p).1 (cone h p).2 (left h t (present h f k)) v

theorem physical (x : Row) (G d i k t : Nat) (j : Int) :
    let a := axis G d i k
    let s := j+↑a.1-↑a.2
    sample (row x G d i k) j t =
      (Rule30.run x (a.1+t) s,Rule30.run x (a.1+t) (s+1)) := by
  dsimp only [sample,row,Flow.Relay.move]
  rw [Flow.resumed,Flow.resumed,show j+1+↑(axis G d i k).1-↑(axis G d i k).2=
    j+↑(axis G d i k).1-↑(axis G d i k).2+1 by omega]

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
