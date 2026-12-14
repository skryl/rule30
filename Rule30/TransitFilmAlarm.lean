import Rule30.TransitFilmEastCheck
import Rule30.TransitFilmWestCheck
import Rule30.TransitFilmMiddleCheck

/-!
Two-sample alarms on arbitrary prescribed walks with unbounded
clearance from both light-cone boundaries. At every tick sample the
current site and either the next site on the same row or the same
site one tick later. The alarm may use any predicate of the two bits.
Every nonempty predicate has false positives on both installations.
-/
namespace Rule30.Transit.Film
open Rotor.Front.Pair.Compass
open Drift (Inside)
open Pulse (Word)

def notices (later : Bool) (A : Bool → Bool → Prop) (r : Nat → Int) (x : Row) :=
  ∃ t, A (run x t (r t)) (run x (t+later.toNat) (r t+(1-(later.toNat:Int))))

theorem transfer {r : Nat → Int} {F : Row → Prop}
    (cover : ∀ m : Mark, m.seen r F)
    {later : Bool} {A : Bool → Bool → Prop} {x : Row}
    (hit : notices later A r x) :
    ∃ y, F y ∧ notices later A r y := by
  obtain ⟨t,g⟩ := hit
  let a := run x t (r t)
  let b := run x (t+later.toNat) (r t+(1-(later.toNat:Int)))
  obtain ⟨y,l,u,p,q⟩ := cover ⟨later,a,b⟩
  refine ⟨y,l,u,?_⟩
  change run y u (r u)=a at p
  change run y (u+later.toNat) (r u+(1-(later.toNat:Int)))=b at q
  rw [p,q]
  exact g

namespace Binary
open Drift.Binary (load off)
open CTS (halted)

theorem all (r : Nat → Int) (p : Inside r) (m : Mark) : m.seen r off := by
  by_cases h : -19≤r 0
  · exact high m p h
  by_cases z : r 0≤ -4993
  · exact low m p z
  exact middle m p (by omega) (by omega)

theorem noAlarm (r : Nat → Int) (p : Inside r) (later : Bool) (A : Bool → Bool → Prop) :
    ¬(∀ w : Word, Halts CTS.next halted (CTS.initial Queue.repeatOne w) ↔
      notices later A r (load w)) := by
  intro h
  obtain ⟨y,⟨w,g,rfl⟩,v⟩ := transfer (all r p) ((h _).mp Queue.finishes)
  exact Queue.Alarm.nonempty g ((h w).mpr v)

end Binary

namespace Hex
open Drift.Hex (off reports)

theorem all (r : Nat → Int) (p : Inside r) (m : Mark) : m.seen r off := by
  by_cases h : -16≤r 0
  · exact high m p h
  by_cases z : r 0≤ -12993
  · exact low m p z
  exact middle m p (by omega) (by omega)

theorem noAlarm (r : Nat → Int) (p : Inside r) (later : Bool) (A : Bool → Bool → Prop) :
    ¬(∀ w : Word, reports w ↔ notices later A r (Ring.code.row w)) := by
  intro h
  obtain ⟨y,⟨w,g,rfl⟩,v⟩ := transfer (all r p) ((h _).mp Ring.hit)
  exact g ((h w).mpr v)

end Hex
end Rule30.Transit.Film
