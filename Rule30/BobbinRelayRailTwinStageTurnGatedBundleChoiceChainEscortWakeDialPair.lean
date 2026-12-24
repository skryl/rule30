import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeDialClock

/-!
On the unmodified 719-label interpreter, divisibility by two and four use fixed offsets from the eastern edge, with one or two raw bits per turn and no calibration table.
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

namespace Dial

variable {x : Row} {e : Int} {u D : Nat}

def edge (x : Row) (e : Int) (t : Nat) := (ray x (e-3) t,ray x (e-4) t)

theorem low (h : Header x e u) (l : D%4=2) (t n : Nat) :
    ray x (e-3) (t+D*n)=ray x (e-3) t ↔ n%2=0 := by
  have a : D=2*(D/2) := by omega
  have b : D/2%2=1 := by omega
  rw [a,Nat.mul_assoc,(shifted h t _).1,Nat.mul_mod,b,Nat.one_mul,Nat.mod_mod]

theorem pair (h : Header x e u) (l : D%4=2) (t n : Nat) :
    edge x e (t+D*n)=edge x e t ↔ n%4=0 := by
  have a : D*2=4*(D/2) := by omega
  have b : D/2%2=1 := by omega
  have w (k : Nat) : ray x (e-4) (t+D*(2*k))=ray x (e-4) t ↔ k%2=0 := by
    rw [←Nat.mul_assoc,a,Nat.mul_assoc,(shifted h t _).2,Nat.mul_mod,b,Nat.one_mul,Nat.mod_mod]
  constructor
  · intro y
    have c := (low h l t n).mp (Prod.mk.inj y).1
    have v := (Prod.mk.inj y).2
    rw [show n=2*(n/2) by omega,w] at v
    omega
  intro z
  apply Prod.ext
  · exact (low h l t n).mpr (by omega)
  · rw [show n=2*(n/2) by omega]
    exact (w _).mpr (by omega)

open Spine (fixedWidth)
theorem frequency : spacing fixedWidth Spine.program.d%4=2 := by
  rw [Spine.dimensions.1,Spine.dimensions.2.1]
  decide +kernel

def eastern (z : Nat) := right (Spine.program.d*Spine.entry z)

theorem physical {z k : Nat} {p q b c : Point}
    (r : admitted z k p) (s : admitted z (k+1) q)
    (a : turnAt z p b) (d : turnAt z q c) :
    let x := Spine.installed z
    let e := eastern z
    let n := iterateSource Spine.program.next (Spine.entry z) (k+1)
    (ray x (e-3) c.1=ray x (e-3) b.1 ↔ n%2=0) ∧
    (edge x e c.1=edge x e b.1 ↔ n%4=0) := by
  have f : repeatable (Spine.installed z) Spine.program fixedWidth (Spine.entry z) :=
    Balanced.loadedRow ..
  have y := dates (Spine.room Rule30.DoubleRelay.Bobbin.Universal.program)
    (Spine.growing Rule30.DoubleRelay.Bobbin.Universal.program) (Nat.le_add_left _ _) f r s a d
  have h : Header (Spine.installed z) (eastern z) (startAt (Spine.program.d*Spine.entry z)) :=
    header ..
  rw [y]
  exact ⟨low h frequency _ _,pair h frequency _ _⟩

end Dial

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
