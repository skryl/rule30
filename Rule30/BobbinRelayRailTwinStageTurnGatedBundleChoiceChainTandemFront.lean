import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTandemPoints

/-!
The first low in the data scan selects the frame. Extra strides
advance complete table periods and preserve the active argument.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tandem
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

variable {M : Machine} {G d i k : Nat} {x : Row}

def opening (x : Row) (G d k : Nat) := Charged.First (fun t => tap x (out G d t)) k

def root (G d k : Nat) := point G (extra G d k) (cycle G*extra G d k)

theorem front (h : Room M G) (f : repeatable x M G i) (l : k≤i) :
    tap x (out G M.d k)=(k != i) := by
  have v := Nat.mul_le_mul_left M.d l
  rw [out,threshold h f (by rw [depart,cycle,Nat.add_mul];omega) (by rw [depart];omega)]
  apply Bool.eq_iff_iff.mpr
  simp only [depart,bne_iff_ne,Ne,Nat.add_left_cancel_iff]
  exact ⟨fun t r => t (congrArg (M.d*·) r),fun t r => t (Nat.eq_of_mul_eq_mul_left M.pos r)⟩

theorem located (h : Room M G) (f : repeatable x M G i) :
    opening x G M.d k ↔ k=i := Charged.earliest (fun _ l => front h f l)

theorem revised (h : Room M G) (f : repeatable x M G i) (k : Nat) :
    repeatable (Flow.Relay.move x (root G M.d k)) M G i := by
  exact restore (r:=extra G M.d k) (p:=cycle G*extra G M.d k) (v:=M.d*i) h f (by rw [cycle,Nat.add_mul];omega) rfl ⟨_,rfl⟩

theorem atMark (G d k : Nat) :
    out G d k=Flow.Paths.join (root G d k) (Junction.mark G (Junction.pace G d) k) := by
  rw [out,root,Junction.mark,←shape,sum,depart,outward,cycle,Junction.pace,
    Nat.add_mul (scale G),Nat.mul_add (cost G+scale G) k,Nat.add_mul (cost G) (scale G) k,
    Nat.add_comm k (extra G d k)]
  congr 1
  omega

theorem atWire (x : Row) (G d k : Nat) (l : Point) :
    tap (Flow.Relay.move x (out G d k)) l=
      tap (Flow.Relay.move x (root G d k)) (Flow.Paths.join (Junction.mark G (Junction.pace G d) k) l) := by
  rw [atMark,←Flow.Relay.joined,Balanced.absolute]

end Tandem

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
