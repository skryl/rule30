import Rule30.TrackPointerRelay

namespace Rule30.TrackPointer
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle

variable {P : CTS.Program} {p : Nat → Int} {s t n x : Nat} {q r : State P}

theorem Cycle.follow (e : Cycle p s q t r) (g : Notice p s q n) :
    Notice p t r n := by
  cases g with
  | now f => have := e.1;rw [f] at this;cases this
  | next m a =>
    obtain ⟨rfl,rfl⟩ := e.unique m
    exact a

theorem Reach.follow (a : Reach p s q) (g : Notice p 0 (Init P p) n) :
    Notice p s q n := by
  induction a with
  | start => exact g
  | step _ e ih => exact e.follow ih

theorem Drive.pending (g : Drive p s q t) (e : Cycle p s q t r) : r.stop=false := by
  obtain ⟨a,c,f,x,_⟩ := g
  obtain ⟨_,_,b,d,v,_,_,w⟩ := e
  obtain ⟨rfl,rfl⟩ := f.unique v
  rw [Wait,if_neg x] at w
  exact w.2.2

/-- Every genuine write timer on a reporting run must return
strictly before the report. No timer can account for a later echo. -/
theorem Send.before (b : Send P p s t x) (g : Notice p 0 (Init P p) n) : t<n := by
  obtain ⟨q,r,z,e,d,_⟩ := b
  have l := d.pending e
  have v := e.follow (z.follow g)
  cases v with
  | now f => rw [f] at l;cases l
  | next m a => exact Nat.lt_of_lt_of_le m.progress a.later

end Rule30.TrackPointer
