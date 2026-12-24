import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortTriggerOrder

/-!
One stationary raw high selects an entire instruction trajectory. The same bit is present on the launch row and no earlier sample is required to identify it.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Trigger
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Launch (guide flight)
open Spine (Growing)

variable {M : Machine} {x : Row} {d i j r a b : Nat}

def Live (x : Row) (M : Machine) (i : Nat) :=
  Launch.horizon (width M.d)≤i ∧ ∃y,Active y (width M.d) (page M i) i ∧ x=home y

def fires (x : Row) (d r a b : Nat) :=
  Rule30.run x (326940*rank d r a b) 408=true

theorem wide (d : Nat) : 2≤width d := by unfold width;omega

theorem positive (f : Live x M i) : 0<i := by
  have h := f.1
  have v := wide M.d
  unfold Launch.horizon at h
  omega

theorem snapshot (h : Supports M) (f : Live x M i) (l : j+2≤width M.d) :
    read x j=(j==card M i) := by
  obtain ⟨_,y,z,rfl⟩ := f
  simpa [page] using lamp (capacity h i) z l

theorem stop (h : Supports M) (f : Live x M i) :
    x 408=true ↔ M.done i := by
  have e := snapshot h f (j:=0) (wide M.d)
  simp only [read,Nat.mul_zero,Int.natCast_zero,Int.sub_zero] at e
  rw [e,beq_iff_eq,eq_comm,zero]

theorem raw (h : Supports M) (f : Live x M i) (l : j+2≤width M.d) :
    read x j=true ↔ j=card M i := by rw [snapshot h f l,beq_iff_eq]

theorem delayed (h : Supports M) (f : Live x M i) (l : 15*j+2≤width M.d) :
    Rule30.run x (326940*j) 408=read x (15*j) := by
  rw [snapshot h f l]
  obtain ⟨t,y,z,rfl⟩ := f
  have e := fixedPin (j:=j) (capacity h i) z l (by unfold Launch.horizon at t;omega)
  simpa [page] using e

theorem pulse (h : Supports M) (f : Live x M i) (v : r<M.d)
    (y : a<radix M.d) (z : b<radix M.d) :
    fires x M.d r a b ↔ ¬M.done i ∧ r=i%M.d ∧
      a=(Charged.line M i).a ∧ b=(Charged.line M i).b := by
  have g := small v y z
  rw [fires,delayed (j:=rank M.d r a b) h f g,raw (j:=15*rank M.d r a b) h f g]
  change address M.d r a b=card M i ↔ _
  by_cases l : M.done i
  · rw [(zero M _).mpr l]
    simp [address,rank,l] <;> omega
  rw [stated l,separate v (Nat.mod_lt _ M.pos) y (h _).1,and_iff_right l]

end Escort.Trigger

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
