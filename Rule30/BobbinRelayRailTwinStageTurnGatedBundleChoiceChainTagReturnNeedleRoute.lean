import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReturnNeedleLand

/-!
The external probes use two cell markers, a bounded rear read and
two trajectory contacts. Their endpoint is the same translated
whole row as the weighted return. No probe acts on the orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tag

namespace Return
open Flow

namespace Needle
open Flow.Paths

variable {p : CTS.Program} {x : Row} {r : Fin p.size} {b c : Bool} {w v : List Bool}

def route (x : Row) (p : CTS.Program) (G : Nat) (P : Point) :=
  let D := radix p
  ∃k m n a j u t,
    scans x G D k m n a ∧ paced x G D m a j ∧
    travel (start G D m a j (m%width p)) G D u=master G D t ∧
    P=Flow.Paths.join (master G D t)
      (pad G D (m%width p) j (digitAt p (m%width p)))

theorem protocol (h : Live x p w.length r b w)
    (e : (CTS.next (p:=p) ⟨r,b::w⟩).tape=c::v) (P : Point) :
    let G := range p w.length
    route x p G P ↔ ∃k a, Marks x p G k a ∧
      P=target G (radix p) k a (digitAt p (k%width p)) := by
  let G := range p w.length
  let D := radix p
  have g : 0<G := positive _ _
  constructor
  · rintro ⟨k,m,n,a,j,u,t,y,l,o,f⟩
    obtain ⟨hm,_,z⟩ := (matchMarks x p g k m n a).mp y
    subst m
    obtain ⟨d,i⟩ := served h e z
    have eq := exactRear l d
    subst j
    obtain ⟨ht,_⟩ := (destination i u t).mp o
    subst t
    exact ⟨k,a,z,f.trans (lands i _)⟩
  rintro ⟨k,a,z,f⟩
  obtain ⟨d,i⟩ := served h e z
  have scan := (matchMarks x p g k k (k/D) a).mpr ⟨rfl,rfl,z⟩
  let q := k/width p
  exact ⟨k,k,k/D,a,_,q,q,scan,d,(destination i q q).mpr ⟨rfl,rfl⟩,
    f.trans (lands i _).symm⟩

theorem complete (h : Live x p w.length r b w)
    (e : (CTS.next (p:=p) ⟨r,b::w⟩).tape=c::v) :
    let G := range p w.length
    let y := CTS.next (p:=p) ⟨r,b::w⟩
    (∃P,route x p G P) ∧
    ∀P,route x p G P →
      Live (Flow.view x P.1 P.2) p w.length y.phase c v ∧
      trigger (Flow.view x P.1 P.2) 0 G (radix p) (address (p:=p) y.phase c v) := by
  have a := emits h e
  constructor
  · exact ⟨_,(protocol h e _).mpr ⟨_,_,a,rfl⟩⟩
  intro P l
  obtain ⟨_,_,z,rfl⟩ := (protocol h e P).mp l
  exact ⟨Return.carry h e z,nextTrigger h e z⟩

theorem uniquePath (h : Live x p w.length r b w)
    (e : (CTS.next (p:=p) ⟨r,b::w⟩).tape=c::v) {P Q : Point}
    (u : route x p (range p w.length) P) (t : route x p (range p w.length) Q) : P=Q := by
  obtain ⟨k,a,z,rfl⟩ := (protocol h e P).mp u
  obtain ⟨m,d,l,rfl⟩ := (protocol h e Q).mp t
  obtain ⟨rfl,rfl⟩ := agrees z l
  rfl

end Needle

end Return

end Tag

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
