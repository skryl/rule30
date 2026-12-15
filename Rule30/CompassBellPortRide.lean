import Rule30.CompassBellPortSpace

/-!
At the end of a pop, leave the head one tick before clearance.
Sweep to the new end and back to the next head at one address
per tick. No switch to a disabled test is used during travel.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Port.Signal
open Pulse (Word)
open Plan (Target)

structure Trip where
  start : Nat
  stop : Nat
  head : Nat
  last : Nat

def Trip.atTick (a : Trip) (i : Nat) :=
  min a.last (min (a.head+(i+2-a.start)) (a.head+1+(a.stop-i)))

def Trip.Good (a : Trip) :=
  2≤a.start ∧ a.start≤a.stop ∧ a.head+1≤a.last

theorem Trip.smooth (a : Trip) (i : Nat) :
    a.atTick i≤a.atTick (i+1)+1 ∧ a.atTick (i+1)≤a.atTick i+1 := by
  unfold atTick
  omega

theorem Trip.Good.starting {a : Trip} (h : a.Good) : a.atTick 0=a.head := by
  unfold Good at h
  unfold atTick
  omega

theorem Trip.Good.finished {a : Trip} (h : a.Good) :
    a.atTick a.stop=a.head+1 := by
  unfold Good at h
  unfold atTick
  omega

variable (p : Target) (j : Nat) (b : Bool) (w v : Word)

theorem append {v : Word} (h : v≠[]) :
    date p j w+(j+(w++v).length+1)≤date p j (w++v) := by
  have a := (end_bounds p j w).2
  have c := (end_bounds p j (w++v)).1
  have f := room (j+(w++v).length)
  have l : 0<v.length := List.length_pos_iff.mpr h
  have u := bigger (show j+w.length+1≤j+(w++v).length by rw [List.length_append];omega)
  rw [grow] at u
  omega

theorem extension : date p j w≤date p j (w++v) := by
  by_cases h : v=[]
  · simp [h]
  have e := append p j w h
  omega

def trip : Trip :=
  ⟨pop p j b w,date p (j+1) (w++v)-date p j (b::w),j,j+1+(w++v).length⟩

theorem arrival :
    date p j (b::w)+(trip p j b w v).stop=date p (j+1) (w++v) := by
  have e := extension p (j+1) w v
  have f := advance p j b w
  dsimp only [trip]
  omega

theorem good : (trip p j b w v).Good := by
  have e := extension p (j+1) w v
  have f := advance p j b w
  have g := (budget p j b w).1
  have r := room j
  dsimp only [Trip.Good,trip]
  omega

theorem crossed {i : Nat} (lt : i<(trip p j b w v).stop)
    (moved : pop p j b w<i+2) :
    ¬Hit ((trip p j b w v).atTick i) (date p j (b::w)+i) := by
  let a := trip p j b w v
  let m := a.atTick i
  have begin := advance p j b w
  have endAt : date p j (b::w)+a.stop=date p (j+1) (w++v) := arrival ..
  have q := positive j
  have r := (end_bounds p j (b::w)).1
  have st : a.start=pop p j b w := rfl
  have en : a.last=j+1+(w++v).length := rfl
  have hd : a.head=j := rfl
  change i<a.stop at lt
  change ¬Hit m _
  have d : m=min a.last (min (a.head+(i+2-a.start)) (a.head+1+(a.stop-i))) := rfl
  by_cases top : m=a.last
  · have hi := (end_bounds p (j+1) (w++v)).2
    rw [top,en]
    exact small (by omega) (by omega)
  by_cases back : m=a.head+1+(a.stop-i)
  · exact inward p (j+1) (w++v) (by omega) (by omega) (by omega) (by omega)
  have run : m=a.head+(i+2-a.start) := by omega
  by_cases one : m=j+1
  · rw [one]
    exact before p (j+1) w (by omega)
  exact outward p (j+1) w (by omega) (by omega) (by omega)

theorem exact {i : Nat} (lt : i<(trip p j b w v).stop) :
    Hit ((trip p j b w v).atTick i) (date p j (b::w)+i) ↔
      i=0 ∧ Bridge.marked p j (b::w) := by
  by_cases m : i+2≤pop p j b w
  · have e : (trip p j b w v).atTick i=j := by
      dsimp only [Trip.atTick,trip]
      omega
    rw [e,during p j b w (by omega)]
  have a := (good p j b w v).1
  change 2≤pop p j b w at a
  exact iff_of_false (crossed p j b w v lt (by omega)) (by omega)

end Rule30.Rotor.Front.Pair.Compass.Bell.Port.Signal
