import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldGrid

/-! No fixed test of any bounded neighborhood of a terminal pin can serve
as a free-standing alarm in this encoding. The copy is on a genuine nonhalting
Rule 30 orbit, and its entire western half-line agrees throughout the window. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
open Two.Residue (Machine)
open Balanced (beat)
open Flow.Paths (Point tap)
open Dwell (Supported)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

def liveForever := install (probeCode 0 0)
def ending (k : Nat) := install (probeCode 1 k)

theorem different (k : Nat) : detect (ending k) ∧ ¬detect liveForever :=
  ⟨stops k,silent 0⟩

theorem repeats (k t : Nat) {m : Nat} (h : 0<m) :
    ∃u : Point, t<u.1 ∧ ∀l p, Visit (ending k) Launch.program.d l p → 0<l →
      k≤p.1 ∧ phaseAt m (Flow.Paths.join p u)=phaseAt m p ∧
        window (ending k) k p=window liveForever k (Flow.Paths.join p u) := by
  obtain ⟨n,w,a⟩ := grid Launch.program (Launch.input (probeCode 1 k)) t h
  refine ⟨_,a,?_⟩
  intro l p v b
  have d := allLater (start _) (start (probeCode 0 0)) supported
    (aligned _) (aligned _) w (long 1 k) v b
  exact ⟨d.1,preserve ..,d.2⟩

theorem copyAtHalt (k t : Nat) {m : Nat} (h : 0<m) :
    ∃l, ∃ p q : Point, Visit (ending k) Launch.program.d l p ∧ tap (ending k) p=true ∧
      k≤p.1 ∧ k≤q.1 ∧ t<q.1 ∧ phaseAt m q=phaseAt m p ∧
      window (ending k) k p=window liveForever k q := by
  obtain ⟨u,w,f⟩ := repeats k t h
  obtain ⟨l,p,v,b⟩ := (different k).1
  obtain ⟨d,e,r⟩ := f l p v (genuine (probeCode 1 k) l p v b)
  refine ⟨l,p,Flow.Paths.join p u,v,b,d,?_,?_,e,r⟩ <;> dsimp only [Flow.Paths.join] <;> omega

/-- Completeness requires the detector to flag the genuine terminal visit.
Soundness requires any flag anywhere on the encoded rows to imply termination. -/
def Recognizes (k m : Nat) (test : Nat × Nat → Window k → Prop) :=
  (∀z l p, Visit (install z) Launch.program.d l p → tap (install z) p=true →
    k≤p.1 → test (phaseAt m p) (window (install z) k p)) ∧
  (∀z (p : Point), k≤p.1 → test (phaseAt m p) (window (install z) k p) → detect (install z))

theorem noLocal {k m : Nat} (h : 0<m) (test : Nat × Nat → Window k → Prop) :
    ¬Recognizes k m test := by
  rintro ⟨c,s⟩
  obtain ⟨l,p,q,v,b,d,e,_,r,w⟩ := copyAtHalt k 0 h
  have z := c (probeCode 1 k) l p v b d
  apply (different k).2
  apply s (probeCode 0 0) q e
  rw [r]
  change test _ (window liveForever k q)
  rw [←w]
  exact z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
