import Rule30.CopperDartSocket

/-! The two actual dyadic ray addresses and the stationary heartbeat are
properties of the same unedited installed orbit for every finite eastern header. -/
namespace Rule30.Copper.Dart
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Queue.Tower.Sentry.Canal
open Duo (active negative)
open Repetition
namespace Socket
variable (s : Socket) (a b : Bool)

theorem shifted (t : Nat) (i : Int) :
    frame (s.board a b) t i=frame (plate s.c a b) t (s.base a+i) := by
  rw [board,frame,Copper.translate,frame,Int.add_assoc]

theorem both :
    let z := s.board a b
    Rightmost (frame z s.c.period) z (s.upper a) ∧
      Rightmost (frame z (s.c.period+s.c.period)) z (s.lower a) := by
  have h := original s.c a b
  have u : s.base a+s.upper a=0 := by unfold upper;omega
  have m : s.base a+s.lower a=0-↑(distance s.c a) := by unfold lower g;omega
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [s.shifted,board,Copper.place,u];exact h.1.1
  · intro i l
    rw [s.shifted,board,Copper.place,h.1.2 _ (by omega)]
  · rw [s.shifted,board,Copper.place,m];exact h.2.1
  intro i l
  rw [s.shifted,board,Copper.place,h.2.2 _ (by omega)]

theorem reported (p : active a b) :
    First (s.seed a b) 0 (s.alarm a) ∧
      Queue.Tower.Sentry.Canal.Pulse (run (s.seed a b) (s.alarm a)) 0 ∧
      Broken (run (s.seed a b)) 0 (s.alarm a+1) := by
  have h := arrival (s.mounted a b) (s.positive a) (s.before a) p
  simp only [Int.sub_self] at h
  exact h

theorem silent :
    (∀t,¬hit (run (s.seed true true) t) 0) ∧ ¬Failed (run (s.seed true true)) 0 := by
  have h := quiet (s.mounted true true) (s.positive true) (s.before true)
  rwa [Int.sub_self] at h

theorem decision :
    (Watched.alarm.eventually (s.seed a b) ↔ active a b) ∧
      (Failed (run (s.seed a b)) 0 ↔ active a b) := by
  have h := verdict (s.mounted a b) (s.positive a) (s.before a)
  simp only [Detector.eventually,atZero]
  simpa only [Int.sub_self] using h

theorem source : Lower (s.seed a b) 0 (2+(s.links-s.contact a)) := by
  have h := Copper.rewound (station (s.mounted a b) (s.positive a))
  have z := Coupler.downstream h (s.links-s.contact a)
  rwa [show (41:Int)*↑s.links-41*↑(s.contact a)-41*↑(s.links-s.contact a:Nat)=0 by
        have := s.before a;omega] at z

end Socket

end Rule30.Copper.Dart
