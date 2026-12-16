import Rule30.TrackPointerDrive

namespace Rule30.TrackPointer
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle

variable {P : CTS.Program} {u : Word} (h : u≠[]) {s t : Nat} {q : State P}

/-- Actual mirror contact and subsequent slow reflection inside this
timer. The time indices refer to one and the same stream of edges. -/
def Mirror (p : Nat → Int) (s : Nat) (q : State P) (n x : Nat) :=
  ∃a c r l m k,Scan p s q.mark a c ∧
    First (Record p) a r ∧ First (Record p) (r+1) l ∧
    Meet r l m x ∧ Visit c m x k ∧ Repeat x (trips (TrackNeedle.update p a c q)) k n

include h in
theorem distance (v : Drive (reading u) s q t) :
    ∃x,epoch u+s<x ∧ s+4*x<t ∧ Mirror (reading u) s q t x := by
  obtain ⟨a,c,d,_,r,l,m,x,k,f,_,j,_,w,b,g⟩ := v
  obtain ⟨i,y⟩ := (exactRecord h).mp f.2.1
  have z := j.unique (twice h y)
  subst l
  have p := Nat.two_pow_pos i
  have ⟨e,o⟩ := w.unique (junction j.1)
  rw [Nat.add_sub_cancel_left] at e o
  have l : m≤c+3*x := by omega
  have := b.unique (visit l)
  have := g.exact
  have := f.1
  have := d.order
  exact ⟨x,by omega,by omega,a,c,r,_,m,k,d,f,j,w,b,g⟩

/-- The event uses no source-state oracle. Distant mirrors belong
to the external timer, not the evolving Rule 30 tape. -/
def Send (P : CTS.Program) (p : Nat → Int) (s t x : Nat) :=
  ∃q r : State P,Reach p s q ∧ Cycle p s q t r ∧ Drive p s q t ∧ Mirror p s q t x

end Rule30.TrackPointer
