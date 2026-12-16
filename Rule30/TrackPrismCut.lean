import Rule30.TrackPrismCapacity

namespace Rule30.TrackPrism
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State origin input
open TrackStripe (input edge depth origin raw Marker)
open TrackNative (delay rank)

def center (u : Word) (a m : Nat) := clear (run (input u) a) (origin u a) m

def OpenTo (u : Word) (a d : Nat) := Full (run (input u) a) (origin u a) d

theorem gate (u : Word) (a m : Nat) :
    center u a m=run (Ruler.frame (input u) a) (m/2) (edge u-↑(m+1:Nat)+↑(m/2:Nat)) := by
  unfold center clear Ruler.frame;rw [shifted];congr 1;unfold origin;omega

theorem zero (u : Word) (m : Nat) :
    run (input u) (m/2) (edge u-↑(m+1:Nat)+↑(m/2:Nat))=false :=
  (TrackStripe.left u _).2 _ (by omega)

variable {a j d m : Nat} (u : Word) (w : 0<a) (e : level a=j+1)

include w e in
theorem early (v : m+1<depth u (j+1)) : center u a m=false := by
  have z := (TrackStripe.mark u w e).after (m/2)
  rw [gate,z.2 _ (by omega),zero]

include w e in
theorem barrier (v : m+1=depth u (j+1)) : center u a m=true := by
  have z := (TrackStripe.mark u w e).after (m/2)
  rw [←v] at z
  rw [gate]
  exact (show ∀b : Bool,b≠false → b=true by decide) _ ((zero u m) ▸ z.1)

include w e in
theorem cutoff : OpenTo u a d ↔ d<depth u (j+1) := by
  rw [OpenTo,capacity]
  constructor
  · intro g
    have v := TrackStripe.far u j
    have p := barrier u w e (show depth u (j+1)-1+1=depth u (j+1) by omega)
    by_cases l : d<depth u (j+1)
    · exact l
    exact False.elim ((show true≠false by decide) (p.symm.trans (g _ (by omega))))
  intro l i f;exact early u w e (by omega)

end Rule30.TrackPrism
