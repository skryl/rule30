import Rule30.QueueDialAnchorTransit

/-! At the first trigger, perform the two marker contacts and wait
for two further arrivals. Shifted times only index wire events in
the proof. No gap or command number is transmitted. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Anchor
open Pulse (Word)
open Gong (release)
open Ruler (frame)
open Ripple (Stream Light)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

variable (p : CTS.Program)

def path (x : Row) (m : Nat) : Nat → Nat → Prop
  | 0,t =>
    ∃u,marker x m (3*m+u) ∧ Ripple.wait (stream x m) u 2 (6*t)
  | n+1,t =>
    ∃s b,path x m n s ∧
      ∃u,Sieve.pop (stream x m) s b u ∧
        Sieve.write (stream x m) (production p (3*n) b) u t

def hit (x : Row) (m n u : Nat) :=
  ∃s q,path p x m n s ∧ Sieve.find (stream x m) s q ∧
    Sieve.answer (stream x m) s q=none ∧ u=3*m+6*s+q+q

variable (w : Word)

theorem route (n t : Nat) :
    path p (seed w) (span w) n t ↔ Sieve.path p Sieve.feed (body w) n t := by
  induction n generalizing t with
  | zero =>
    rw [path,Sieve.path,Sieve.start]
    simp only [marked,delivered,Sieve.opening]
    exact exists_congr fun u => and_congr (by omega) Iff.rfl
  | succ n ih =>
    rw [path,Sieve.path]
    simp only [ih,delivered]

theorem shared (n u : Nat) :
    hit p (seed w) (span w) n u ↔
      ∃t,Sieve.report p (Orbit.code.row w) n t ∧ u=t+2*body w+6 := by
  simp only [hit,route,delivered,Sieve.report,Kite.triggered,Orbit.starts]
  constructor
  · rintro ⟨s,q,h,l,g,rfl⟩
    refine ⟨_,⟨_,s,q,rfl,by rw [Sieve.physical];exact h,by rw [Sieve.physical];exact l,
      by rw [Sieve.physical];exact g,rfl⟩,?_⟩
    unfold span;omega
  rintro ⟨t,⟨d,s,q,rfl,h,l,g,rfl⟩,rfl⟩
  rw [Sieve.physical] at h l g
  exact ⟨s,q,h,l,g,by unfold span;omega⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Anchor
