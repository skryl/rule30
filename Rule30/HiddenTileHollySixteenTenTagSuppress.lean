import Rule30.HiddenTileHollySixteenTenTagPinChart

/-! A one-site intervention during the write. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Pin
open Ivy.Bud (Stored)
open Fir (view)

def before (x : Row) := view (run x 13023) 105
def altered (x : Row) := flip (run x 13024) 104
def resumed (x : Row) := run (altered x) 239
variable {x y : Row} {b : Bool}

theorem prepared (g : Present x (turn 2 y) (record b)) :
    Stored (before x) (feed (build 14 y)) (width3 b) (value3 b) := by
  have h := (launched g).receive
  rw [receiver,if_pos (by decide)] at h
  have t : Stored (port (start x) 1070) (Print.receiver y) 38 (message (record b)) := ⟨h.1,h.2⟩
  have e : Stored (Recurrent.frame (port (start x) 1070) 1) (build 18 y) (width0 b) (value0 b) :=
    Holly.route (qs:=Print.land) (x:=port (start x) 1070) (y:=build 18 y) (n:=38) (a:=message (record b)) (w:=width0 b) (b:=value0 b) (ps:=cert0 b) Print.safe t (receipt b)
  have h1 := Sixteen.transform (y:=build 17 y) e (pass1 b)
  have h2 := Sixteen.transform (y:=build 16 y) h1 (pass2 b)
  have h3 := Sixteen.transform (y:=build 15 y) h2 (pass3 b)
  have l : slide (slide (slide (Recurrent.frame (port (start x) 1070) 1)))=before x := by
    have f (z : Row) : Recurrent.frame z 1=view (run z 13) (-6) := by
      funext u;rw [Recurrent.frame,view];congr 1;omega
    funext j
    rw [slide,slide,slide,f,port.actual,start,before,Fir.view_run,←run_add,Fir.view_run,←run_add,
      Fir.view_run,←run_add,Fir.view_run,←run_add,Fir.view_run,←run_add,
      view,view,view,view,view,view,view]
    congr 1 <;> omega
  rw [l] at h3
  exact h3

theorem rawBit (g : Present x (turn 2 y) (record b)) : run x 13024 104=b := by
  have h := prepared g
  have m : before x (-2)=false := by rw [h.base _ (by decide),feed,if_neg (by decide)];rfl
  have n : before x (-1)=false := by rw [h.base _ (by decide),feed,if_neg (by decide)];rfl
  have p : before x 0=b := by
    have u := h.word 0 ((by decide : ∀v : Bool,0<width3 v) b)
    rw [Int.natCast_zero,Int.add_zero] at u
    rw [←u];exact (by decide : ∀v : Bool,(value3 v).testBit 0=v) b
  have d : run (before x) 1 (-1)=b := by
    change Rule30.localRule (before x (-2)) (before x (-1)) (before x 0)=b
    rw [m,n,p]
    cases b <;> rfl
  rw [before,Fir.view_run,view,←run_add] at d
  exact d

theorem edited (g : Present x (turn 2 y) (record b)) :
    Present (resumed x) y (remaining b) := by
  have h := prepared g
  have w := transform h (pass4 b) (clocks b)
  have e : run (change (before x)) 1=view (altered x) 105 := by
    rw [single h.base,before,Fir.view_run,←run_add,altered]
    funext j
    rw [flip,view,view,flip]
    simp only [show (105:Int)+j=104 ↔ j= -1 by omega,show (13023:Nat)+1=13024 by decide]
  have p : orbit (slide (change (before x))) 14=resumed x := by
    funext j
    rw [orbit,slide,Fir.view_run,←run_add,show 16+16*14=1+239 by decide,run_add,e,
      Fir.view_run,view,view,view,resumed]
    congr 1;omega
  rw [←(finish b).1] at w
  have r := Sixteen.route w (finish b).2
  rw [(finish b).1,p] at r
  exact r

theorem unedited (g : Present x (turn 2 y) (record b)) :
    Present (run x period) y (product b) := by
  have h := returned g
  rw [(by decide +kernel : ∀v : Bool,move 2 (record v)=product v) b] at h
  exact h

end Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Pin
