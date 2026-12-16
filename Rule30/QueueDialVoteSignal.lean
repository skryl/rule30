import Rule30.QueueDialVoteClock

/-! Single defects lock the sender. Zero defects return to a
protected live trajectory. Two or three launch a packet, with a
self-synchronized stationary three-sample detector. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Vote
open Tower.Sentry.Canal
open Tower.Sentry.Canal.Edge (block)
open Watched.Control.Seven.Edge.Sound
open Port.Vertical (three)

def pairDate (m : Nat) := date m+(156+129*count m)
def alarm (m : Nat) := pairDate m+1

variable (m : Nat) (v : Bits) (l : 127≤m)
include l

theorem sender (q : v.result=true) : First (stage m v) (d m) 156 := by
  simpa using (actual m v l).arrive q 0

theorem packet (q : v.result=true) :
    Tower.Sentry.Canal.Pulse (run (stage m v) 285) (d m-41) := by
  have r := (actual m v l).send (y:=run (stage m v)) (Repetition.ordinary _ _) q 0
  rw [show d m-41*↑(0+1:Nat)=d m-41 by omega,Nat.mul_zero,Nat.add_zero] at r
  exact r.1

theorem dispatch (q : v.result=true) :
    Watched.Control.First (initial m v) (pairDate m) := by
  have h := (actual m v l).arrive q (count m)
  rw [show d m-41*↑(count m)=0 by unfold d;omega] at h
  refine ⟨(atZero _).mpr (by rw [pairDate,run_add,arrive m v l];exact h.1),?_⟩
  intro i hi
  by_cases e : i≤date m
  · exact earlier m v l _ e
  rw [show i=date m+(i-date m) by omega,run_add,arrive m v l,atZero]
  exact h.2 _ (by unfold pairDate at hi;omega)

omit l in
private theorem protectedRest : Off (rest m) (d m) := by
  intro n k
  have h := (block (when m+k)).far (link m-1+n)
  have a := range m
  rw [run_add] at h
  rw [rest,Latch.move,hit,Latch.translate,Latch.translate,
    show d m-41*↑n-shift m=0-41*↑(link m-1+n+1:Nat) by unfold shift;omega,
    show d m-41*↑n+1-shift m=0-41*↑(link m-1+n+1:Nat)+1 by unfold shift;omega]
  exact h

theorem blocked (q : v.result=false) : Off (stage m v) (d m) := by
  cases h : v.a || v.b || v.c with
  | true => exact (actual m v l).closed q h
  | false =>
    simp only [Bool.or_eq_false_iff] at h
    have u : stage m v=rest m := by
      funext i
      simp [stage,Poll.change,h.1.1,h.1.2,h.2]
    rw [u]
    exact protectedRest m

theorem never (q : v.result=false) : ¬Watched.alarm.eventually (initial m v) := by
  rintro ⟨i,h⟩
  by_cases e : i≤date m
  · exact earlier m v l _ e h
  rw [show i=date m+(i-date m) by omega,run_add,arrive m v l,atZero] at h
  have f := blocked m v l q (count m) (i-date m)
  rw [show d m-41*↑(count m)=0 by unfold d;omega] at f
  exact f h

theorem yes (q : v.result=true) :
    Port.Vertical.first (three (initial m v)) (alarm m) := by
  have e : pairDate m%13=11 := by unfold pairDate count;omega
  have f := failure (west m v l) (dispatch m v l q) e (by unfold pairDate;omega)
  exact (Port.Vertical.missing f (by omega)).1

theorem no (q : v.result=false) (i : Nat) : ¬three (initial m v) i :=
  (Port.Vertical.quietColumn
    (Watched.Control.Seven.Edge.Sound.quiet (west m v l) (never m v l q)) i).1

theorem reports : Crossing.read (initial m v) ↔ v.result=true := by
  cases q : v.result with
  | false => exact iff_of_false (fun ⟨i,h⟩ => no m v l q i h) (by decide)
  | true => exact iff_of_true ⟨_,(yes m v l q).1⟩ rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Vote
