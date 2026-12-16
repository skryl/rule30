import Rule30.CopperOboeWire

/-! Exact stationary alarm for one distinguished halt of an eight-phase interpreter with a completely arbitrary continuation. Other halts remain silent. -/
namespace Rule30.Copper.Oboe
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

namespace Job
variable (z : Job) (v : Bool)

theorem first : Watched.Control.First (z.row true) (Chant.due z.rig) :=
  Chant.first z.rig (z.tape true) (z.contact true)

theorem never (t : Nat) : ¬Watched.alarm.fires (run (z.row false) t) :=
  Chant.silent z.rig (z.tape false) (z.contact false) t

theorem criterion : Watched.alarm.eventually (z.row v) ↔ v=true := by
  cases v
  · exact iff_of_false (fun ⟨t,q⟩ => z.never t q) Bool.false_ne_true
  exact iff_of_true ⟨_,z.first.1⟩ rfl

theorem detector : Watched.alarm.eventually ((Chant.encoding z.rig).row (z.tape v)) ↔ z.reached v := by
  rw [z.installed,z.flag,z.criterion]

theorem safe : Watched.alarm.eventually (z.row v) → z.stop v :=
  fun e => (z.outcome v).mpr (Or.inl ((z.criterion v).mp e))

theorem vetoContact : Watched.alarm.eventually (Unison.reset z.rig (z.tape v)) ↔ v=false :=
  (Unison.receiver z.rig (z.tape v)).trans (iff_of_eq (congrArg (·=false) (z.contact v)))

theorem cycles :
    (∃j,∀i,Triple (z.root v) (j+i) ↔ i%40=0) ↔ v=true ∨ z.targetStop := by
  rw [←z.outcome v]
  have g := z.liveSource v
  constructor
  · rintro ⟨j,u⟩
    exact g.explicit.mp ⟨_,(u 0).mpr rfl⟩
  intro h
  obtain ⟨j,l⟩ := g.stable h
  have w : iterateSource CTS.next (z.root v) j=Track.Latch.seed Verse.P := by
    simpa only [Nat.mul_zero,Nat.add_zero] using (l 0).1
  refine ⟨j,?_⟩
  intro i
  rw [Triple,High,High,High,Nat.add_assoc j i,Nat.add_assoc j i 20,
    plus _ j i,plus _ j (i+10),plus _ j (i+20),w]
  exact Track.Latch.triple_iff Verse.P i

end Job

def install {n : Nat} (p : Code n) (s : State n) (r : Nat) : Job := ⟨⟨n,p,s.pc⟩,s.x,s.y,r⟩

theorem paired {n : Nat} (p : Code n) (s : State n) (r : Nat) :
    let z := install p s r
    Watched.Control.First (z.row true) (Chant.due z.rig) ∧
    (∀t,¬Watched.alarm.fires (run (z.row false) t)) ∧
    (∀v,Watched.alarm.eventually (z.row v) ↔ z.reached v) ∧
    (∀v,z.stop v ↔ v=true ∨ runs p s) ∧
    (∀j,z.runAt false (2*r+2+(s.y+j))=
      lift jump (lift (embed z.target s.y) (iterateSource (Two.step p) s j))) ∧
    ((∃j,∀i,Triple (z.root false) (j+i) ↔ i%40=0) ↔ runs p s) := by
  let z := install p s r
  refine ⟨z.first,z.never,fun v => (z.criterion v).trans (z.flag v).symm,z.outcome,z.trajectoryAt,?_⟩
  exact (z.cycles false).trans (or_iff_right Bool.false_ne_true)

end Rule30.Copper.Oboe
