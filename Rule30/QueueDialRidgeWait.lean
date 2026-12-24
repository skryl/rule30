import Rule30.QueueDialRidgeCache

/-! The outward query can use a simultaneous pulse. On the return
leg each inward hop arrives two ticks after a lower station's
corresponding pulse. It always beats that station's next pulse. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ridge
open Pulse (Word)
open Gong (release)
open Ripple (layer network history wait)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def align (x : Row) (s q t : Nat) :=
  6*s+q≤t ∧ layer x q t≠none ∧ ∀u,6*s+q≤u → u<t → layer x q u=none

theorem aligned (s q t : Nat) (p : 0<s) :
    align root s q t ↔ t=Ripple.date q (prior s q+1) := by
  obtain ⟨l,h⟩ := slot s q p
  have y := active q (prior s q)
  constructor
  · rintro ⟨e,m,f⟩
    rcases Nat.lt_trichotomy t (Ripple.date q (prior s q+1)) with g|g|g
    · exact False.elim (m (Ripple.between (network q) _ _ (by omega) g))
    · exact g
    exact False.elim (y (f _ h g))
  rintro rfl
  exact ⟨h,y,fun u e m => Ripple.between (network q) _ _ (by omega) m⟩

theorem ahead (q a : Nat) : Ripple.date q a+2<Ripple.date q (a+1) := by
  rw [Ripple.advance,Nat.mul_one]
  have := Nat.two_pow_pos q;omega

theorem shifted (q a t : Nat) :
    Ripple.next (layer root q) (Ripple.date q a+2) t ↔ t=Ripple.date q (a+1) := by
  have g := ahead q a
  have h := active q a
  constructor
  · rintro ⟨l,e,m⟩
    rcases Nat.lt_trichotomy t (Ripple.date q (a+1)) with u|u|u
    · exact False.elim (e (Ripple.between (network q) _ _ (by omega) u))
    · exact u
    exact False.elim (h (m _ g u))
  rintro rfl
  exact ⟨g,h,fun u l m => Ripple.between (network q) _ _ (by omega) m⟩

theorem inward (q a k t : Nat) :
    wait (layer root q) (Ripple.date q a+2) (k+1) t ↔ t=Ripple.date q (a+1+k) := by
  rw [wait]
  simp only [shifted]
  constructor
  · rintro ⟨v,rfl,h⟩
    exact (Ripple.counted (network q) _ _ _).mp h
  exact fun h => ⟨_,rfl,(Ripple.counted (network q) _ _ _).mpr h⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ridge
