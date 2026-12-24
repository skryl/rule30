import Rule30.QueueDialOrbitDates

/-! Release a marker at a packet time s. At packet time t chase it.
Travel is in ordinary ticks. The first contact sends a full-speed
return, reaching the receiver at packet time 2t-s. Nothing remains
in the lane after this echo. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Orbit
open Pulse (Word)
open Gong (release)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def third (u : Nat) := (u+2)/3

theorem motion (u : Nat) :
    third (u+1)=third u+(if u%3=0 then 1 else 0) := by
  unfold third;split <;> omega

def echo (s t u : Nat) :=
  s≤t ∧ ∃a,third (6*(t-s)+a)=a ∧
    (∀k<a,k<third (6*(t-s)+k)) ∧ 6*u=6*t+a+a

theorem reflect (s t u : Nat) : echo s t u ↔ s≤t ∧ s+u=2*t := by
  unfold echo third
  constructor
  · rintro ⟨l,a,f,g,y⟩
    by_cases h : 3*(t-s)<a
    · have := g _ h;omega
    omega
  rintro ⟨l,g⟩
  exact ⟨l,3*(t-s),by omega,fun k h => by omega,by omega⟩

theorem later (s t u : Nat) (h : echo s t u) : s≤t ∧ t≤u := by
  have := (reflect ..).mp h;omega

def burst (x : Row) (s : Nat) (b : Bool) (u : Nat) :=
  if answer (packet x s)=none then
    ∃q,first x (s+1) q ∧ (if b then first x (q+1) u else echo s q u)
  else
    ∃r q h z,first x s r ∧ first x (r+1) q ∧ first x (q+1) h ∧
      echo s (if b then r else q) z ∧ echo z h u

theorem forward (x : Row) (s : Nat) (b : Bool) (u : Nat) (g : burst x s b u) :
    s<u := by
  unfold burst at g
  split at g
  · obtain ⟨q,f,h⟩ := g
    have y := f.1
    split at h
    · have := h.1;omega
    have := later _ _ _ h;omega
  obtain ⟨r,q,h,z,a,c,d,_,f⟩ := g
  have := a.1;have := c.1;have := d.1;have := later _ _ _ f;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Orbit
