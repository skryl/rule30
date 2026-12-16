import Rule30.TrackMeshAlarm

namespace Rule30.TrackMesh
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackRay (Ray depth tip)
open TrackStation (Board place bit Pass EndAt Known Fresh Choose)
open TrackStation (Aligned State start)

/-- Map an auxiliary depth to lab coordinates at a microtick. -/
def lab (B : Board) (m d : Nat) := B.origin+↑(m/2)-↑d

/-- The reply at depth zero launches a final outward line. At even
microticks it moves west one lab cell per generation. The receiver
at lab coordinate zero listens on this separate auxiliary channel. -/
def Cross (B : Board) (n T : Nat) :=
  ∃d,T=n+2*d ∧ First (fun j => lab B (n+2*j) (2*j)=0) 0 d

def Stop (B : Board) (P : CTS.Program) (T : Nat) :=
  ∃n,Alarm B P n ∧ Cross B n T

variable {B : Board} {P : CTS.Program} {s n T : Nat} {q : State P}

theorem Signal.even (g : Signal B s q n) : n%2=0 := by
  induction g with
  | here => unfold stamp;omega
  | next _ _ ih => exact ih

theorem crossing (u : Word) (e : n%2=0) :
    Cross (place u) n T ↔ T=2*n+2*(place u).origin.toNat := by
  have h : 0≤(place u).origin := by
    change 0≤ -anchor u
    rw [anchor,TrackRay.tap];omega
  constructor
  · rintro ⟨d,v,_,z,_⟩
    unfold lab at z;omega
  rintro rfl
  refine ⟨n/2+(place u).origin.toNat,by omega,Nat.zero_le _,?_,?_⟩
  · unfold lab;omega
  intro d l k
  unfold lab;omega

variable {u : Word} (h : u≠[])

include h in
theorem halt (P : CTS.Program) :
    (∃n,Stop (place u) P n) ↔ Halts CTS.next CTS.halted (CTS.initial P u) := by
  rw [←detector h]
  constructor
  · rintro ⟨_,n,a,_⟩;exact ⟨n,a⟩
  rintro ⟨n,a⟩
  exact ⟨_,n,a,(crossing u (Signal.even a)).mpr rfl⟩

include h in
theorem sole (x : Stop (place u) P n) (y : Stop (place u) P T) : n=T := by
  obtain ⟨a,v,f⟩ := x
  obtain ⟨b,w,g⟩ := y
  have := unique h (TrackStation.boot h P) v w
  subst b
  exact ((crossing u (Signal.even v)).mp f).trans ((crossing u (Signal.even v)).mp g).symm

end Rule30.TrackMesh
