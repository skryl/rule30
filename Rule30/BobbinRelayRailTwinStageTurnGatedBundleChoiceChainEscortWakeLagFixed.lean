import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeLagEqual

/-! Two strips of equal size on the fixed 719-label interpreter. They contain the new argument, including at a final visit, without adjacent strips having to overlap. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace Chain.Escort.Wake.Lag
open Two.Residue (Machine)
open Balanced (Room Active)

open Flow.Paths (Point)
open Rule30.DoubleRelay.Bobbin
open Spine (fixedWidth entry)
variable {z k : Nat} {p q b c : Point}

def quotient (z k : Nat) := iterateSource Spine.program.next (entry z) k/Spine.program.d
def widthAtTurn (z k : Nat) :=
  allowance fixedWidth Spine.program.d (quotient z k)+length fixedWidth Spine.program.d

theorem faithful (r : admitted z k p) (s : admitted z (k+1) q)
    (u : turnAt z p b) (w : turnAt z q c) :
    fixedRead fixedWidth Spine.program.d (quotient z k)
      (clip (Spine.installed z) b.1) (clip (Spine.installed z) c.1) =
        iterateSource Spine.program.next (entry z) (k+1) ∧
    b.1+widthAtTurn z k<c.1 ∧
    ∀e l,admitted z (k+2) e → turnAt z e l → c.1+widthAtTurn z k<l.1 :=
  matched Universal.program (Spine.room Universal.program)
    (by unfold fixedWidth Spine.budget;omega)
    (i:=entry z) (Balanced.loadedRow ..) r s u w

theorem prefixTest {a a' b b' : Tape}
    (u : ∀t≤widthAtTurn z k,a t=a' t) (v : ∀t≤widthAtTurn z k,b t=b' t) :
    fixedRead fixedWidth Spine.program.d (quotient z k) a b=
    fixedRead fixedWidth Spine.program.d (quotient z k) a' b' :=
  strips (G:=fixedWidth) (d:=Spine.program.d) (A:=allowance fixedWidth Spine.program.d (quotient z k))
    (B:=allowance fixedWidth Spine.program.d (quotient z k)) u v

end Chain.Escort.Wake.Lag

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
