import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortLaunchRead

/-!
A bit at the start of a selector differs from the bridge bit in each chosen phase. A finite prefix locates the first bridge.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

namespace Launch

variable {d j k : Nat}

theorem repeated (v : k<1687) (h : j≤d) :
    Stage.copies 1687 Twin.selector d bridge (1687*j+k)=
      if j=d then bridge k else Twin.selector k := by
  induction d generalizing j with
  | zero =>
    rw [show j=0 by omega,Nat.mul_zero,Nat.zero_add,if_pos rfl,Stage.copies]
  | succ d ih =>
    rw [Stage.copies,Rec.concat]
    cases j with
    | zero => rw [Nat.mul_zero,Nat.zero_add,if_pos v,if_neg (by omega)]
    | succ j =>
      rw [if_neg (by omega),show 1687*(j+1)+k-1687=1687*j+k by omega,ih (by omega)]
      simp only [Nat.succ.injEq]

theorem bit (D : Nat) (b : Bool) (h : j≤d) :
    Flow.block d b (8698+1687*j+tag D)=(j != d) := by
  obtain ⟨_,v,_,f,g⟩ := lookup D
  rw [Flow.block,Rec.concat,if_neg (by omega),Rec.concat,if_neg (by omega),
    Rec.concat,if_neg (by omega),Choice.copies,
    show 8698+1687*j+tag D-1120-195-635=1687*(4+j)+tag D by omega,
    repeated (by omega) (by omega),f,g]
  by_cases t : j=d
  · rw [if_pos (by omega),t];simp
  rw [if_neg (by omega),bne_iff_ne.mpr t]

theorem block (u : Flow.Program) (r D : Nat) (e : u r=d) (h : j≤d) :
    Flow.film u 0 (Flow.distance u r+(8698+1687*j+tag D))=(j != d) := by
  have a := congrFun (Flow.tailAt u 0 r) (8698+1687*j+tag D)
  have b : Flow.after u r 0=d := by rw [Flow.after,Nat.zero_add,e]
  have v := (lookup D).2.1
  rw [drop] at a
  rw [a,Flow.splitFilm,b,Flow.emit,Rec.concat,if_pos (by unfold Flow.size Chain.span;omega),bit _ _ h]

end Launch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
