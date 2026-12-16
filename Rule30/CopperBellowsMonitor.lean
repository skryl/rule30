import Rule30.CopperBellowsInterval

/-! One four-bit test, using a pair of adjacent fixed sites twice. Arbitrary late starts work. A sufficient erasure condition is arbitrarily late intact doubling intervals. -/
namespace Rule30.Copper.Bellows
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Track.Mirror (tape)
open Forte (row rig)

def listen (z : Row) (t : Nat) := ring z 0 t

/-- Arbitrarily late unmasked intervals of the form [N,2N).
An erased observation is omitted, never replaced with a positive. -/
def clear (keep : Nat → Bool) :=
  ∀n,∃N,n≤N ∧ ∀i,N≤i → i<2*N → keep i=true

variable {x y j : Nat}

theorem never (h : y<x) (t : Nat) : ¬listen (Forte.row x y) t := by
  rw [Forte.board]
  exact noReport (rig x y) (tape x y)
    ((Forte.joint x y).1.contact.trans (decide_eq_false (Nat.not_le.mpr h))) t

theorem onset (h : x≤y) : listen (Forte.row x y) (date x y-12) ∧
    ∀t,t<date x y-12 → ¬listen (Forte.row x y) t := by
  rw [Forte.board]
  exact first (rig x y) (tape x y) ((Forte.joint x y).1.contact.trans (decide_eq_true h))

theorem window (h : x≤y) {N : Nat} (a : date x y≤N) :
    ∃t,N≤t ∧ t+13<2*N ∧ listen (Forte.row x y) t := by
  rw [Forte.board]
  exact doubling (rig x y) (tape x y) ((Forte.joint x y).1.contact.trans (decide_eq_true h)) N a

theorem sound {t : Nat} (e : listen (Forte.row x y) t) : Track.Mirror.halts x y :=
  (Track.Mirror.decides x y).mpr (Nat.le_of_not_gt fun d => never d t e)

theorem erased (x y n : Nat) (keep : Nat → Bool) (h : clear keep) :
    (∃t,n≤t ∧ keep t=true ∧ keep (t+13)=true ∧ listen (Forte.row x y) t) ↔
      Track.Mirror.halts x y := by
  constructor
  · rintro ⟨_,_,_,_,g⟩
    exact sound g
  intro e
  obtain ⟨N,p,q⟩ := h (max n (date x y))
  obtain ⟨t,a,b,c⟩ := window ((Track.Mirror.decides x y).mp e) (N:=N) (by omega)
  exact ⟨t,by omega,q t a (by omega),q _ (by omega) b,c⟩

theorem late (x y n : Nat) :
    (∃t,n≤t ∧ listen (Forte.row x y) t) ↔ Track.Mirror.halts x y := by
  constructor
  · rintro ⟨_,_,g⟩
    exact sound g
  intro e
  obtain ⟨t,a,_,c⟩ := window ((Track.Mirror.decides x y).mp e) (N:=n+date x y) (by omega)
  exact ⟨t,by omega,c⟩

end Rule30.Copper.Bellows
