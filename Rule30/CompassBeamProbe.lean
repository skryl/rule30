import Rule30.CompassBeamWidth

/-!
With the current span w, choose a fixed pair of sites at separation
143. After this measurement the only return test is their first
mismatch. The observation positions are relative to the append
origin. Their distance grows with the end address.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Beam
open HeadPilot (live)
open Pulse (Word)
open Ring (body scale row launch)

def site (c d w : Nat) : Int := 6+↑(c*(w/d))

def Probe (x : Row) (a c d t : Nat) :=
  ∃ w, Width (run x (32*a)) w ∧ Watch x (32*a) (site c d w) (32*t)

theorem probeUnique {x : Row} {a c d t u : Nat}
    (p : Probe x a c d t) (g : Probe x a c d u) : t=u := by
  obtain ⟨w,f,h⟩ := p
  obtain ⟨z,r,v⟩ := g
  rw [only f r] at h
  have := watchUnique h v
  omega

theorem vacant (j c : Nat) :
    Probe (row j []) 0 c 26 (scale j*c) := by
  refine ⟨_,atStrobe (launch j []) 0,?_⟩
  have e : 64*(launch j []+0)/26=32*scale j := by rw [Ring.tip];omega
  rw [site,e,show c*(32*scale j)=32*(scale j*c) by ac_rfl]
  exact watch (present _) (by omega)

theorem reached {j a : Nat} {u : Word} {b : Bool}
    (g : Shuttle.Find (row j (u++[b])) (j+u.length) a) :
    launch j (u++[b])+a=scale (j+u.length)*208 := by
  obtain ⟨_,p⟩ := Shuttle.found.mp g
  exact (Ring.reaches p).2.2

theorem loaded (j : Nat) (u : Word) (b : Bool) {v : Word} (h : v≠[]) :
    ∃ a, Shuttle.Find (row j (u++[b])) (j+u.length) a ∧
      Probe (row j (u++[b])) a (Shuttle.half v) 208
        (2*(scale (j+u.length)*Shuttle.half v)) := by
  obtain ⟨a,f,_,r⟩ := Shuttle.through j u b
  refine ⟨a,f,_,atStrobe _ _,?_⟩
  let s := scale (j+u.length)
  have e : 64*(launch j (u++[b])+a)/208=64*s := by rw [reached f];unfold s;omega
  have z := Shuttle.long (j+u.length) h
  rw [site,e,show Shuttle.half v*(64*s)=32*(2*(s*Shuttle.half v)) by
    rw [show 64=32*2 by decide];ac_rfl]
  exact watch (present _) (by unfold s;omega)

end Rule30.Rotor.Front.Pair.Compass.Beam
