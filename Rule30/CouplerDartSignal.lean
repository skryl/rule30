import Rule30.CouplerDartBoard

/-! The same launch site, contact time, receiver phase, and alarm date
for all branches. Every claim concerns the uninterrupted orbit from tick zero. -/
namespace Rule30.Coupler.FixedPair
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age parse Move)
open Queue.Tower.Sentry.Canal
open Copper
open Copper.Dart (Ray Socket distance lane Ready flight placement sample latency)
open Duo (active negative)
open Ruler (frame)
open Repetition

variable (s : Socket) (a b : Bool)

theorem source : Lower (seed s a b) 0 (2+(s.links-s.contact true)) := by
  have h := Copper.rewound (Dart.station (mounted s a b) (s.positive true))
  have z := Coupler.downstream h (s.links-s.contact true)
  rwa [show (41:Int)*↑s.links-41*↑(s.contact true)-41*↑(s.links-s.contact true:Nat)=0 by
        have := s.before true;omega] at z

theorem trail (t : Nat) (l : t≤flight (s.g true)) :
    let x := run (seed s a b) (s.time+t)
    x (s.upper true-↑t)=a ∧ x (s.lower true+↑t)=(!b) := by
  dsimp only
  rw [run_add,installed,target,s.departureAt,Copper.translate,Copper.translate]
  have h : s.base true+(s.upper true-↑t)=0-↑t := by unfold Dart.Socket.upper;omega
  have g : s.base true+(s.lower true+↑t)=0-↑(distance s.c true)+↑t := by
    unfold Dart.Socket.lower Dart.Socket.upper Dart.Socket.g;omega
  rw [h,g]
  exact ⟨Dart.upperPin s.c true b a t l,Dart.lowerPin s.c true b a t l⟩

theorem packet (p : active a b) :
    let x := seed s a b
    let d := (41:Int)*↑s.links
    trace (run x (s.contact true)) d 2 (latency (s.g true)) ∧
      Queue.Tower.Sentry.Canal.Pulse (run x (s.contact true+latency (s.g true))) d := by
  obtain ⟨u,v⟩ := Dart.send (mounted s a b) (s.positive true) p
  rw [←run_add] at v
  exact ⟨u,v⟩

theorem reported (p : active a b) :
    First (seed s a b) 0 (s.alarm true) ∧
      Queue.Tower.Sentry.Canal.Pulse (run (seed s a b) (s.alarm true)) 0 ∧
      Broken (run (seed s a b)) 0 (s.alarm true+1) := by
  have h := Dart.arrival (mounted s a b) (s.positive true) (s.before true) p
  simp only [Int.sub_self] at h
  exact h

theorem silent :
    (∀t,¬hit (run (seed s true true) t) 0) ∧ ¬Failed (run (seed s true true)) 0 := by
  have h := Dart.quiet (mounted s true true) (s.positive true) (s.before true)
  rwa [Int.sub_self] at h

theorem decision :
    (Watched.alarm.eventually (seed s a b) ↔ active a b) ∧
      (Failed (run (seed s a b)) 0 ↔ active a b) := by
  have h := Dart.verdict (mounted s a b) (s.positive true) (s.before true)
  simp only [Detector.eventually,atZero]
  simpa only [Int.sub_self] using h

theorem finite : Edge.Finite (seed s a b) :=
  ⟨_,support s a b⟩

theorem common (i : Int) (l : s.upper true-↑s.time<i) :
    seed s a b i=s.seed true true i := by
  apply Edge.previous (finite s a b) ⟨_,s.support true true⟩ (t:=s.time)
    (a:=s.upper true-↑s.time+1) _ i (by omega)
  intro j h
  rw [frame,installed,frame,s.installed]
  exact above s a b _ (by omega)

theorem frontier :
    seed s a b (s.upper true-↑s.time)=s.seed true true (s.upper true-↑s.time) ↔ a=true := by
  constructor
  · intro h
    have w (i : Int) (l : s.upper true-↑s.time≤i) : seed s a b i=s.seed true true i := by
      by_cases p : s.upper true-↑s.time=i
      · subst i; exact h
      exact common s a b i (by omega)
    have e : run (seed s a b) s.time (s.upper true)=run (s.seed true true) s.time (s.upper true) :=
      light_cone (fun i l _ => w i (by omega))
    rw [installed,(pins s a b).1,(s.pins true true).1] at e
    exact e
  intro g
  apply Edge.previous (finite s a b) ⟨_,s.support true true⟩ (t:=s.time)
    (a:=s.upper true-↑s.time) _ _ (Int.le_refl _)
  intro j h
  rw [frame,installed,frame,s.installed]
  by_cases e : j+↑s.time=s.upper true
  · rw [e,(pins s a b).1,g,←s.installed,(s.pins true true).1]
  exact above s a b _ (by omega)

end Rule30.Coupler.FixedPair
