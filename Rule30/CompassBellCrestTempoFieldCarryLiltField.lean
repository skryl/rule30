import Rule30.CompassBellCrestTempoFieldCarryLiltShield

/-! The same low column covers all 570 ticks after the contacts. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Lilt
open Pulse (Word)
open Recur
open Choral


open Rule30.HiddenTile
open Routing.Op (LeftEq)
open Fir (view)

def port (x : Row) := run (depart x) 1100

variable {x y v w : Row} {a b e f : Bool} {t k : Nat} {m q : Menu}

theorem stage (h : LeftEq x (Choral.cover b (Oak.drive.make y))) :
    Stage (port x) (-1182) (bank y) 71 (strip 9 (x 0) b) := by
  have g := primed h
  have u := (Recur.start g.1).stage
  rw [g.2.1] at u
  exact u

theorem align (x : Row) (k : Nat) :
    port (Recur.gate x k)=view (run x (period*k+8614)) (-7514) := by
  rw [port,depart,Fir.view_run,Recur.gate,←run_add,←run_add]

theorem shifted (x : Row) (k : Nat) (e f : Bool) (t : Nat) :
    exercise (port (Recur.gate x k)) (Recur.gate x k 0) e f t=
      view (Tap.trace x k e f (period*k+8614+t)) (-7514) := by
  rw [exercise,align,Tap.trace,if_neg (by omega : ¬period*k+8614+t<period*k+8614),Nat.add_sub_cancel_left,
    show period*k+8614+t-(period*k+8614+delay (Recur.gate x k 0))=
      t-delay (Recur.gate x k 0) by omega]
  split
  · rw [if_pos (by omega),Carry.first,Carry.first,Tap.move,Fir.view_run,show (-7514:Int)+(-1182+119)= -8696+119 by omega]
  rw [if_neg (by omega),Carry.next,Carry.first,Tap.move,Fir.view_run,Tap.move,Fir.view_run,
    Carry.next,Carry.first,show (-7514:Int)+(-1182+119)= -8696+119 by omega,
    show (-7514:Int)+(-1182+115+↑(delay (Recur.gate x k 0)))=
      -8696+115+↑(delay (Recur.gate x k 0)) by omega]

theorem stable (h : Choral.Loaded m 0 x) (g : Choral.Loaded q 0 y)
    (k : Nat) (e f : Bool) (l : t<570) :
    Tap.trace x k e f (period*k+8614+t) Oak.station=
      run y (period*k+8614+t) Oak.station := by
  have v := exerciseAt (stage (h.live k).1.covered) (stage (g.live k).1.covered).1 l e f
  rw [shifted,align,Fir.view_run,view,view,←run_add] at v
  exact v

theorem early (g : LeftEq x (Choral.cover b v)) (h : LeftEq y (Choral.cover b v))
    (p : x 0=y 0) (l : t<9184) :
    run x t Oak.station=run y t Oak.station := by
  by_cases u : t<7514
  · exact light_cone (fun i _ hi => (g i (by unfold Oak.station at hi;omega)).trans
      (h i (by unfold Oak.station at hi;omega)).symm)
  have s := primed g
  have d := primed h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt u)
  have a : run (depart x) i (-1206)=run (depart y) i (-1206) := by
    apply light_cone
    intro j _ hi
    by_cases q : j<0
    · exact (s.1 _ q).trans (d.1 _ q).symm
    rw [p] at s
    have c : j.toNat<(slow (y 0)).size := by have := (Choral.checked (y 0)).1;omega
    have e := (s.2.2.1 _ c).trans (d.2.2.1 _ c).symm
    rwa [show (0:Int)+↑j.toNat=j by omega] at e
  rw [depart,depart,Fir.view_run,Fir.view_run,view,view,←run_add,←run_add] at a
  exact a

theorem compare (g : LeftEq x (Choral.cover b (Oak.drive.make v)))
    (h : LeftEq y (Choral.cover b (Oak.drive.make v))) (p : x 0=y 0) (l : t<period) :
    run x t Oak.station=run y t Oak.station := by
  by_cases u : t<9184
  · exact early g h p u
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt u)
  have r := (Choral.emitted g).common (Choral.emitted h) (t:=i) (by unfold period at l;omega)
  rw [Recur.out,Recur.out,Fir.view_run,Fir.view_run,view,view,←run_add,←run_add,p] at r
  exact Classical.byContradiction (fun a => (r.mp a).2 rfl)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Lilt
