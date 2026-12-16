import Rule30.PentaEqualTrioSource
import Rule30.FlareEchoWire

/-! The three Boolean parameters choose ray polarities on successive
time intervals. Only a polarity change requires a diagnostic toggle.
All intervals are in one physical trajectory. -/
namespace Rule30.Penta.Equal.Trio
open Rotor.Front.Pair.Compass
open Queue.Flare
open Watched.Control.Motion.Vault (Ray.walk)
open Retry (issue sourceSite)
open Tidepool (Edit)
open Pin.Passage (Verdict)
open TideKernel.Trio (short long)
open TideKernel.Cursor (skip)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
variable {x y f g b : Bool}

def program (x y f g b : Bool) := Match.Tide.trio (issue x y) (sourceSite x y) f g b

def trial (x y f g b : Bool) :=
  Edit.movie (Pin.shift 165904 6) (program x y f g b) (Retry.row x y)

def first (x y f : Bool) :=
  Echo.switch (Retry.row x y) (issue x y) (Retry.whereAt x y) (!f)

def middle (x y f g : Bool) :=
  Echo.switch (first x y f) short (Retry.whereAt x y+↑short) (f != g)

def last (x y f g b : Bool) :=
  Echo.switch (middle x y f g) long (Retry.whereAt x y+↑short+↑long) (g != b)

theorem stages (x y f g b : Bool) (n : Nat) :
    trial x y f g b n=
    if n<issue x y then run (Retry.row x y) n 2 else
    if n-issue x y<short then run (first x y f) (n-issue x y) 2 else
    if n-issue x y-short<long then run (middle x y f g) (n-issue x y-short) 2 else
      run (last x y f g b) (n-issue x y-short-long) 2 := by
  simp only [trial,program,Match.Tide.trio,Edit.movie,first,middle,last,Retry.whereAt,
    Int.natCast_add]
  rw [show (↑(sourceSite x y):Int)+↑short+Pin.shift 165904 6=
      ↑(sourceSite x y)+Pin.shift 165904 6+↑short by omega,
    show (↑(sourceSite x y):Int)+↑short+↑long+Pin.shift 165904 6=
      ↑(sourceSite x y)+Pin.shift 165904 6+↑short+↑long by omega]

theorem rays (x y f g b : Bool) :
    Echo.SourceRay (Retry.row x y) (issue x y) (Retry.whereAt x y) f (first x y f) ∧
    Echo.SourceRay (Retry.row x y) (issue x y+short) (Retry.whereAt x y+↑short) g
      (middle x y f g) ∧
    Echo.SourceRay (Retry.row x y) (issue x y+short+long)
      (Retry.whereAt x y+↑short+↑long) b (last x y f g b) := by
  have r := Echo.sent (Retry.row x y) (issue x y) (Retry.whereAt x y) f
  have s := r.change short g
  exact ⟨r,s,s.change long b⟩

theorem readings (h : (x || y)=true) (f g b : Bool) :
    first x y f (Retry.whereAt x y)=f ∧
    middle x y f g (Retry.whereAt x y+↑short)=g ∧
    last x y f g b (Retry.whereAt x y+↑short+↑long)=b := by
  obtain ⟨r,s,t⟩ := rays x y f g b
  obtain ⟨i,j,k⟩ := physical h
  exact ⟨r.read i,s.read j,t.read k⟩

theorem unedited (x y : Bool) :
    trial x y true true true=fun n => run (Retry.row x y) n 2 := by
  apply Edit.unedited
  intro f l
  simp only [program,Match.Tide.trio,List.mem_cons,List.not_mem_nil,or_false] at l
  rcases l with rfl|rfl|rfl <;> rfl

theorem result (x y f g b : Bool) :
    Verdict (trial x y f g b)
      (TideKernel.Trio.result (bits x y <<< 2) (issue x y) (sourceSite x y) 165904 f g b)
      10784175 := by
  rw [←Retry.geometry.2.2.2]
  exact Match.Tide.trioReport (data x y) (lane x y) f g b (by decide)
    (room x y).1 (room x y).2

end Rule30.Penta.Equal.Trio
