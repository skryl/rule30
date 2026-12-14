import Rule30.CompassRingCoverTail
import Rule30.Cook

/-!
A filter applied at every tick to five consecutive readings of one
absolute site, or to five adjacent absolute sites at one tick, cannot
detect the Ring pilot. The empty input alone supplies every word.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ring.Cover
open CTS (initial next)
open Cook (Marker)
open Pulse (Word)

def hits (w : Word) := Halts next Plan.pilot.marked (initial Plan.pilot.prog w)

def window (a : Bool) (i : Int) (x : Row) (t : Nat) : Fin 5 → Bool :=
  fun k => run x (t+dt a k.val) (i+↑(dx a k.val))

theorem allWindows (a : Bool) (i : Int) (w : Fin 5 → Bool) :
    ∃ t, window a i emptyRow t=w := by
  let f (n : Nat) := if h : n<5 then w ⟨n,h⟩ else false
  obtain ⟨t,g⟩ := allFive a i f
  exact ⟨t,funext fun k => (g k.val k.isLt).trans (by simp [f,k.isLt])⟩

theorem noFilter (a : Bool) (i : Int) (test : (Fin 5 → Bool) → Prop) :
    ¬(∀ w, hits w ↔ ∃ t, test (window a i (code.row w) t)) := by
  intro h
  obtain ⟨t,u⟩ := (h _).mp hit
  obtain ⟨v,e⟩ := allWindows a i (window a i (code.row [false,false,true]) t)
  apply miss
  exact (h []).mpr ⟨v,by rw [←show emptyRow=code.row [] from rfl,e];exact u⟩

theorem short (m : Marker) (h : m.word.length≤5) (i : Int) :
    ∃ t, m.present emptyRow t i := by
  let a := match m.axis with | .space => false | .time => true
  let f (n : Nat) := m.word[n]?.getD false
  obtain ⟨t,g⟩ := allFive a i f
  refine ⟨t,fun k => ?_⟩
  have d : dt a k.val=m.dt k := by unfold a dt Cook.Marker.dt;cases m.axis <;> rfl
  have j : dx a k.val=m.dx k := by unfold a dx Cook.Marker.dx;cases m.axis <;> rfl
  have u := g k.val (by omega)
  rw [d,j] at u
  simp only [f,List.getElem?_eq_getElem k.isLt,Option.getD_some] at u
  exact u

theorem noMarker (m : Marker) (h : m.word.length≤5) (i : Int) :
    ¬(∀ w, hits w ↔ ∃ t, m.present (code.row w) t i) :=
  fun g => miss ((g []).mpr (short m h i))

theorem noDetector (d : Detector) (h : d.pattern.length≤5) :
    ¬(∀ w, hits w ↔ d.eventually (code.row w)) := by
  intro g
  obtain ⟨t,f⟩ := short ⟨.space,d.pattern,d.nonempty⟩ h d.start
  exact miss ((g []).mpr ⟨t,f⟩)

end Rule30.Rotor.Front.Pair.Compass.Ring.Cover
