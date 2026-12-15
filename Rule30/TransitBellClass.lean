import Rule30.TransitBellClock

/-!
The exact phase information in the collections of views made with
six or seven rows. The threshold is sharp even on the entire family
of unrestricted strobe indices.
-/
namespace Rule30.Transit.Stride.Chime
open HeadPilot (seed live)
open Packet (evolve)
open ForwardSlice (lag)
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem sixRead {s u m : Nat}
    (e : views lag 0 m 6 (live s) 4=views lag 0 m 6 (live u) 4) : s%26=u%26 := by
  have c := short (p:=832) e (by decide) (ForwardSlice.positive 4)
    (by decide) (forwardBand 4 (by decide))
  have v : (32*s+1)%832=(32*u+1)%832 := by
    apply c
    intro t w _ _ _ h
    have a := higher (fun j l => h j (by omega))
    have b := lower (d:=9) (p:=64) (by decide +kernel) (by decide) (by decide +kernel) h
    omega
  omega

theorem six (s u : Nat) {m : Nat} (divide : m ∣ 832) :
    views lag 0 m 6 (live s)=views lag 0 m 6 (live u) ↔ s%26=u%26 := by
  refine ⟨fun e => sixRead (congrFun e 4),?_⟩
  intro c
  have q := master (d:=14) (p:=64) (by decide +kernel) (by decide)
  exact sameSets (k:=10) q (by decide) (by decide) divide
    (show (32*s+1)%832=(32*u+1)%832 by omega)

theorem sevenRead {s u m : Nat}
    (e : views lag 0 m 7 (live s) 10=views lag 0 m 7 (live u) 10) : s%104=u%104 := by
  have c := short (p:=3328) e (by decide) (ForwardSlice.positive 10)
    (by decide) (forwardBand 10 (by decide))
  have v : (32*s+1)%3328=(32*u+1)%3328 := by
    apply c
    intro t w _ _ _ h
    have a := higher (fun j l => h j (by omega))
    have b := lower (d:=16) (p:=256) (by decide +kernel) (by decide) (by decide +kernel) h
    omega
  omega

theorem seven (s u : Nat) {m : Nat} (divide : m ∣ 3328) :
    views lag 0 m 7 (live s)=views lag 0 m 7 (live u) ↔ s%104=u%104 := by
  refine ⟨fun e => sevenRead (congrFun e 10),?_⟩
  intro c
  have q := master (d:=17) (p:=256) (by decide +kernel) (by decide)
  exact sameSets (k:=12) q (by decide) (by decide) divide
    (show (32*s+1)%3328=(32*u+1)%3328 by omega)

end Rule30.Transit.Stride.Chime
