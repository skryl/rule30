import Rule30.CyclicScanHornSirenWrite

/-! The same horizontal and vertical alarms detect genuine 0110 writes. The criterion holds on every ordinary Rule 30 tick, including between reads, writes, command joins and complete flag generations. -/
namespace Rule30.CyclicScan.HornSiren
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
open Rotor.Front.Pair.Compass.Siren (flag Burst)
open Key
set_option Elab.async false

def Signal (s : Plan) (b : Bool) (t : Nat) :=
  ∃k, t=dateAt k ∧ send (s k) b=flag

theorem silent (q r : Key) (d : Nat) (h : d<7) (u : d≠4) :
    cost (command q r d).pre<5 := by
  rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=5 ∨ d=6 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl
  · rw [command];decide
  · rw [command];decide
  · rw [command];decide
  · rw [command];decide
  · exact (screened q r).1
  · exact (screened q r).2

theorem testAt (s : Plan) (b : Bool) (k : Nat) :
    active (script s (7*k+4)) (state (script s) 0 (begins s b) (7*k+4)) ↔ send (s k) b=flag := by
  rw [show 7*k+4=7*k+3+1 from rfl,state,Nat.zero_add,lookup _ _ _ (by decide),writing]
  rw [show 7*k+3+1=7*k+4 from rfl,lookup _ _ _ (by decide)]
  exact (mark _).trans (sensed _ _)

theorem timed (s : Plan) (b : Bool) (t : Nat) :
    (∃n, t=anchor n ∧ active (script s n) (state (script s) 0 (begins s b) n))
    ↔ Signal s b t := by
  constructor
  · rintro ⟨n,rfl,h⟩
    by_cases a : n%7=4
    · obtain ⟨k,rfl⟩ := (show ∃k,n=7*k+4 from ⟨n/7,by omega⟩)
      exact ⟨k,rfl,(testAt s b k).mp h⟩
    have l : cost (script s n).pre<5 := silent _ _ _ (by omega) a
    exact False.elim ((Nat.ne_of_lt l) h.1)
  rintro ⟨k,rfl,u⟩
  exact ⟨7*k+4,rfl,(testAt s b k).mpr u⟩

variable {x : Row} {s : Plan} {b : Bool}

theorem Ready.alarm (g : Ready x s b) (t : Nat) :
    (found x t ↔ Signal s b t) ∧ (detector.fires (run x t) ↔ Signal s b t) :=
  ⟨(Aligned.decode g t).trans (timed _ _ _),(Aligned.detect g t).trans (timed _ _ _)⟩

theorem Ready.literal (g : Ready x s b) (t : Nat) :
    detector.fires (run x t) ↔ ∃k,t=dateAt k ∧ pins (run x (writeTime k))=flag := by
  rw [(g.alarm _).2,Signal]
  apply exists_congr
  exact fun k => and_congr_right fun _ => (g.writes k).2.2.1.symm

theorem Ready.adjacent (g : Ready x s b) (t : Nat) :
    detector.fires (run x t) ↔ ∃k,t=dateAt k ∧ Burst (payload (run x (writeTime k))) := by
  rw [(g.alarm _).2,Signal]
  apply exists_congr
  intro k
  rw [(g.writes k).1,written]

theorem Ready.quiet (g : Ready x s false) (t : Nat) :
    ¬detector.fires (run x t) ∧ ¬found x t := by
  rw [(g.alarm t).1,(g.alarm t).2,and_self]
  rintro ⟨k,_,h⟩
  exact Bool.false_ne_true ((flagged _ _).mp h).2

theorem Ready.interval (g : Ready x s b) (k r : Nat) (l : r<86009) :
    detector.fires (run x (readTime k+r)) ↔ r=50100 ∧ send (s k) b=flag := by
  rw [(g.alarm _).2,Signal]
  constructor
  · rintro ⟨j,e,h⟩
    unfold readTime dateAt anchor period at e
    exact ⟨by omega,by rwa [show k=j by omega]⟩
  rintro ⟨rfl,h⟩
  exact ⟨k,by unfold readTime dateAt anchor period;omega,h⟩

end Rule30.CyclicScan.HornSiren
