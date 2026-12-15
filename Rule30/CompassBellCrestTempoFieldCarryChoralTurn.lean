import Rule30.CompassBellCrestTempoFieldCarryChoralCross

/-! Every tick at the probe agrees between two copies having
the same initial selector and the same unread western program. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
open Pulse (Word)
open Recur


open Routing.Op (LeftEq)
open Rule30.HiddenTile
open Fir (view)
open Two.Feedback.Five

variable {x y z : Row} {c : Bool} {t : Nat}

theorem close (g : LeftEq x (prime z)) (h : LeftEq y (prime z))
    (p : x 0=y 0) (l : t≤1670) :
    run (depart x) t (-320)=run (depart y) t (-320) := by
  have u := primed g
  have v := primed h
  apply light_cone
  intro i _ hi
  by_cases e : i<0
  · exact (u.1 _ e).trans (v.1 _ e).symm
  have q := u.2.2.1
  rw [p] at q
  have m : i.toNat<(slow (y 0)).size := by have := (checked (y 0)).1;omega
  have s := (q _ m).trans (v.2.2.1 _ m).symm
  rwa [show (0:Int)+↑i.toNat=i by omega] at s

theorem compare (g : LeftEq x (cover c (Oak.drive.make z)))
    (h : LeftEq y (cover c (Oak.drive.make z))) (p : x 0=y 0) (q : t<period) :
    run x t probe=run y t probe := by
  by_cases l : t<7514
  · exact light_cone (fun i _ hi => (g i (by unfold probe at hi;omega)).trans
      (h i (by unfold probe at hi;omega)).symm)
  by_cases u : t<9184
  · have f := close g h p (t:=t-7514) (by omega)
    rwa [depart,depart,Fir.view_run,Fir.view_run,view,view,←run_add,←run_add,
      show 7514+(t-7514)=t by omega] at f
  have f := wave g h p (t:=t-9184) (by unfold period at *;omega)
  rwa [Recur.out,Recur.out,Fir.view_run,Fir.view_run,view,view,←run_add,←run_add,
    show 9184+(t-9184)=t by omega] at f

def job (b : Bool) : Guarded.Tile where
  ticks := 9184
  cells := 17881
  pos := by decide
  act := fun a => !(Recur.result a b)
  make := cover b
  Observed x := Contacts (run (depart x) 1100) (-1100) (x 0) b
  preserve := preserve
  send := by
    intro x y h _
    have eq : Guarded.after x 9184 17881=Recur.out x := by
      funext i
      rw [Guarded.after,Rotor.Front.shift,Ruler.frame,Recur.out,view]
      congr 1;omega
    dsimp only
    unfold Guarded.after at eq
    rw [eq]
    have l := primed h
    have f := (Recur.start l.1).contacts
    rw [l.2.1] at f
    exact ⟨f,emitted h⟩

def turn (b : Bool) := Guarded.block (job b) [Oak.drive]

theorem duration (b : Bool) : (turn b).ticks=period ∧ (turn b).cells=period := by
  change 9184+(Oak.drive.ticks+0)=period ∧ 17881+(Oak.drive.cells+0)=period
  rw [Oak.duration.1,Oak.duration.2]
  exact ⟨rfl,rfl⟩

theorem turnMake (b : Bool) (x : Row) : (turn b).make x=cover b (Oak.drive.make x) := by
  simp only [turn,blockTwo,job]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
