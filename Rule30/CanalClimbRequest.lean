import Rule30.CanalClimbBlocks

/-! The trigger on the moving field is present exactly at the selected
cycle. Every earlier cycle has the recurring field and lacks its trigger.
Only site zero needs to be monitored during execution. -/
namespace Rule30.CanalClimb.Choice
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open QueueVeto.Contact
open CanalClimb.Return
open Packet

def trigger (x : Row) (k : Nat) :=
  Has (run x (16*k)) (edge k+94) 42 (2^41)

variable {m k : Nat} {d : Int} {l : List Nat} {x : Row} {v : Nat → Bool}

theorem wire (u : Installed x 0 k) :
    trigger x k ↔ Has (run x (16*k)) (edge k+1) 135 CanalClimb.Return.send := by
  unfold Installed at u
  rw [Int.zero_add] at u
  have b : Has (run x (16*k)) (edge k+1) 93 base := u.2
  have e : CanalClimb.Return.send=Plan.Packed.join 1 93 base (2^41) := by decide +kernel
  rw [e,show 135=93+42 by decide,trigger,show edge k+94=edge k+1+↑(93:Nat) by omega]
  exact ⟨fun a => b.append a,fun a => a.split.2⟩

theorem receive (u : Installed x 0 k) (g : trigger x k) :
    First x 0 (date k) := by
  have a : Lower (run x (16*k)) (edge k) 0 := by
    unfold Installed at u
    rw [Int.zero_add] at u
    exact u.1
  obtain ⟨p,r⟩ := high a ((wire u).mp g)
  have c := (deliver p r (3*k)).1
  rw [show edge k-41*↑(3*k:Nat)=0 by unfold edge;omega] at c
  rw [show date k=16*k+(349+129*(3*k)) by unfold date;omega]
  refine ⟨by rw [run_add];exact c.1,?_⟩
  intro i h
  by_cases e : i<16*k
  · simpa using u.dark 0 i e
  rw [show i=16*k+(i-16*k) by omega,run_add]
  exact c.2 _ (by omega)

theorem Plan.read (p : Plan m d l) (v : Nat → Bool) (i : Nat) :
    Installed (board m v l) 0 i ∧ trigger (board m v l) i ↔ request v l=some i := by
  have a := p.outcome v
  constructor
  · rintro ⟨u,t⟩
    have z := receive u t
    cases e : request v l with
    | none =>
      rw [e] at a
      rw [show board m v l=stock m from a] at z
      have r : ¬hit (run (stock m) (date i)) 0 := by simpa using silent m 0 (date i)
      exact False.elim (r z.1)
    | some j =>
      rw [e] at a
      have s : On (board m v l) j := a
      have q := s.report.1
      rcases Nat.lt_trichotomy (date i) (date j) with b|b|b
      · exact False.elim (q.2 _ b z.1)
      · rw [show j=i by unfold date at b;omega]
      exact False.elim (z.2 _ b q.1)
  intro f
  rw [f] at a
  have s : On (board m v l) i := a
  exact ⟨s.repaired,(wire s.repaired).mpr s.receive⟩

theorem Plan.service (p : Plan m d l) (e : request v l=some k) :
    Onset (three (board m v l) 0) (date k+1) ∧
    ∀ i≤k, Installed (board m v l) 0 i ∧
      (trigger (board m v l) i ↔ i=k) := by
  have a := p.outcome v
  rw [e] at a
  have s : On (board m v l) k := a
  refine ⟨s.alarm.1,?_⟩
  intro i u
  have z : Installed (board m v l) 0 i := through s.repaired u
  have r := p.read v i
  rw [e] at r
  refine ⟨z,?_⟩
  simpa only [z,true_and,Option.some.injEq,eq_comm] using r

end Rule30.CanalClimb.Choice
