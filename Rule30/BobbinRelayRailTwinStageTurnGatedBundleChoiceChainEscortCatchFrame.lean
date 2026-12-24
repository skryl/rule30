import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortCatch

/-!
At a true frame boundary, a single fixed westward offset tests whether the program is at phase zero. This works even when the front argument is nonzero.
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

namespace Catch
open Flow.Paths (join)

variable {M : Machine} {G i r : Nat} {x : Row}

def shifted (M : Machine) (G r : Nat) :=
  Flow.after (bank M G) (Balanced.base G r)

theorem weighted (h : Room M G) (r : Nat) :
    Flow.film (shifted M G r) 0 (45279*G+10388)=(Balanced.weight M r != 1) := by
  have a := Flow.tailAt (bank M G) 0 (Balanced.base G r)
  rw [(Balanced.complete h r).1] at a
  obtain ⟨e,z,t⟩ := arm h r
  have b := Flow.tailAt (bank M G) 0 (Balanced.arm G r 1)
  rw [z,e] at b
  have w : Flow.after (bank M G) (Balanced.arm G r 1) 0=Balanced.weight M r := by
    rw [Flow.after,Nat.zero_add,t]
  have q := congrFun b 10388
  rw [drop] at q
  rw [shifted,←a,drop,←Nat.add_assoc,q,Flow.splitFilm,w,Flow.emit,Rec.concat,
    if_pos (by unfold Flow.size Chain.span;omega),block _ (by unfold Balanced.weight;omega)]

theorem positive (g : Growing M) (r : Nat) : 0<(Charged.line M r).a := by
  by_cases a : M.done r
  · have e : M.lookup r=none := a
    rw [Charged.line,e]
    exact M.pos
  have := (g r a).1
  omega

theorem lamp (h : Room M G) (g : Growing M)
    (f : Tag.Return.Fresh x (shifted M G r) i) :
    x (408-↑(mark G))=(r%M.d != 0) := by
  obtain ⟨u,n,B,_,rfl⟩ := f
  rw [Flow.row,Double.config,RingScan.row,if_neg (by unfold mark;omega),
    Flow.ready,Flow.page,Rec.concat,if_neg (by unfold mark;omega)]
  refine Eq.trans (congrArg (Flow.film (shifted M G r) 0)
    (show _=45279*G+10388 by unfold mark;omega)) ?_
  rw [weighted h,Balanced.weight]
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne,bne_iff_ne]
  by_cases t : r%M.d=0
  · simp [t]
  exact iff_of_true (by have := Nat.mul_pos (positive g r) (Nat.pos_of_ne_zero t);omega) t

end Catch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
