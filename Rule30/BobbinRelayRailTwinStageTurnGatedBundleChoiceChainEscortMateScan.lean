import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFinite

/-!
The scan proceeds until the first split. Each arm tests the first command bit at its own contact.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Mate
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Two.Ray (Table)
open Dwell (Supported)

variable {d j k : Nat} {x : Row} {M : Machine} {s : Bool} {p q : Point}

theorem quiet {u : Mode} (no : ∀i,u≠.send i) :
    Emit x d s ⟨u,p⟩ q ↔ Emit x d s (step x d s ⟨u,p⟩) q := by
  refine ⟨?_, Emit.next⟩
  intro a
  cases a with
  | now => exact False.elim (no _ rfl)
  | next b => exact b

theorem slide (p q v : Point) : Flow.Paths.join (Flow.Paths.join p q) v=Flow.Paths.join (Flow.Paths.join p v) q := by
  simp only [Flow.Paths.join,Prod.mk.injEq]
  omega

def gateAt (d : Nat) (s : Bool) (k : Nat) : State :=
  ⟨.scan,Flow.Paths.join (hit d s k) GuardRun.gate⟩

def readAt (p : Point) (i : Fin 5) : State :=
  ⟨.read i,Flow.Paths.join (Flow.Paths.join p (Flash.wall (value i) 0)) Dwell.pin⟩

theorem seek (f : Port x M j) (s : Bool) (q : Point) (a : k≤j) :
    signal x M.d s q ↔ Emit x M.d s (gateAt M.d s k) q := by
  induction k with
  | zero =>
    have z : hit M.d s 0=(0,0) := by simp [hit,Flash.wall,Spine.formula]
    simp only [signal,first,gateAt,z,Flow.Paths.join,Nat.zero_add]
  | succ k ih =>
    have w := (split f s (show k≤j by omega)).mpr (by omega)
    rw [ih (by omega),gateAt,quiet (by intro i y;cases y)]
    simp only [step,sense,w,beq_self_eq_true,Bool.not_true,table,
      Bool.false_eq_true,ite_false,slide _ GuardRun.gate,advance,gateAt]

theorem firstBit (f : Port x M j) (s : Bool) (q : Point) :
    signal x M.d s q ↔ Emit x M.d s (readAt (hit M.d s j) 0) q := by
  have w : (GuardRun.guard x (Flow.Paths.join (hit M.d s j) GuardRun.gate) == (true,true))=false := by
    rw [beq_eq_false_iff_ne]
    exact fun a => Nat.lt_irrefl _ ((split f s (Nat.le_refl _)).mp a)
  have y : Flow.Paths.join GuardRun.gate beginRead=Flow.Paths.join (Flash.wall (value 0) 0) Dwell.pin := by
    change Flow.Paths.join GuardRun.gate beginRead=Flow.Paths.join (Flash.wall 2 0) Dwell.pin
    rw [Flash.wall,Spine.formula]
    simp only [Flow.Paths.join, GuardRun.gate,beginRead,Dwell.pin, Prod.mk.injEq]
  rw [seek f s q (Nat.le_refl j),gateAt,quiet (by intro i y;cases y)]
  simp only [step,sense,w,Bool.not_false,table,ite_true,readAt,Balanced.associating,y]

end Escort.Mate

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
