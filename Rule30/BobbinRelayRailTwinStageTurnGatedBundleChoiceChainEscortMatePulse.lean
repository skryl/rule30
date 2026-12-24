import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateWait

/-!
Each train has exactly one common pulse with the other. The co-located event sits at the very next command pin.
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

variable {d j k m : Nat} {x : Row} {M : Machine} {s : Bool} {p q : Point} {i : Fin 5}

theorem itinerary {a : State} :
    Emit x d s a q ↔ ∃n i,iterateSource (step x d s) a n=⟨.send i,q⟩ := by
  constructor
  · intro t
    induction t with
    | now => exact ⟨0,_,rfl⟩
    | next t ih =>
      obtain ⟨n,z,y⟩ := ih
      exact ⟨n+1,z,y⟩
  rintro ⟨n,z,y⟩
  induction n generalizing a with
  | zero =>
    rw [iterateSource] at y
    rw [y]
    exact Emit.now
  | succ n ih => exact Emit.next (ih y)

theorem train (x : Row) (d : Nat) (s : Bool) (p : Point) (i : Fin 5) (m k n : Nat) :
    iterateSource (step x d s) (sendAt p d s i m k) n=sendAt p d s i m (k+n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [iterateSource,sending,ih,Nat.add_right_comm k 1 n,Nat.add_assoc]

theorem endpoints (f : Port x M j) (g : Supported M) (l : ¬M.done j) (s : Bool) (q : Point) :
    signal x M.d s q ↔ ∃k,0<k ∧
      Flow.Paths.join (point M.d s j (Dwell.key M j) (Dwell.delay M j) k) Dwell.pin=q := by
  obtain ⟨i,e⟩ := existsSlot (g.2.2 j l).1
  rw [replies f g l e,itinerary]
  constructor
  · rintro ⟨n,u,t⟩
    rw [train,sendAt,e] at t
    exact ⟨1+n,by omega,congrArg State.pos t⟩
  rintro ⟨k,y,w⟩
  refine ⟨k-1,i,?_⟩
  rw [train,show 1+(k-1)=k by omega,sendAt,e,←w]
  rfl

theorem remove (p q v : Point) :
    Flow.Paths.join p v=Flow.Paths.join q v ↔ p=q := by
  simp only [Flow.Paths.join,Prod.mk.injEq,Nat.add_right_cancel_iff,Prod.ext_iff]

theorem rendezvous (f : Port x M j) (g : Supported M) (l : ¬M.done j) (q : Point) :
    togetherAt x M.d q ↔ q=meeting M j := by
  rw [togetherAt,endpoints f g l,endpoints f g l]
  simp only [remove]
  constructor
  · rintro ⟨⟨k,_,y⟩,⟨r,_,t⟩⟩
    have z := ((unique g l).mp (y.trans t.symm)).2
    subst k
    exact y.symm
  rintro rfl
  have a := (enough g l).1
  exact ⟨⟨_,a,rfl⟩,_,a,((unique g l).mpr ⟨rfl,rfl⟩).symm⟩

end Escort.Mate

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
