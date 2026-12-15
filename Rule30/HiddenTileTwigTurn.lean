import Rule30.HiddenTileTwigCore

/-! A live turn reads one slot as a raw writer and returns the
child occupancy alongside the other slot. Apply any chosen map
to that pair before the next turn. All maps have equal duration. -/
namespace Rule30.HiddenTile.Twig
open Willow (Slot pair older newer encode static route)
open Two.Feedback.Five (State Held)
open Fir (view)
open Recurrent (frame)

abbrev Map := Slot → Slot
def inMap (u : State) := first (Willow.unpack u)
def undo (u : State) : Slot := [3,0,1,2,0][u.val]!
def outMap (m : Map) (u : State) := encode (m (undo u))
def make (m : Map) (y : Row) := static inMap (core (static (outMap m) y))
def Turn (x : Row) (i : Slot) (m : Map) (y : Row) := Held x (make m y) (encode i)
def read (x : Row) := tape (frame x 10)
def duration : Nat := 23509
def shift : Int := -15976
def orbit (x : Row) (n : Nat) := view (run x (duration*n)) (shift*↑n)
def change (x : Row) (d j : Nat) := Alder.change x (15977+d) (-15913+↑j)

variable {x y : Row} {i : Slot} {m : Map} {r : Bool} {d j : Nat}

theorem undo.last (i : Slot) : undo (Twig.last i)=i := by decide +revert

theorem ten (x : Row) : frame x 10=view (run x 130) (-60) := by
  funext k
  rw [frame,view]
  congr 1;omega

theorem Turn.begin (g : Turn x i m y) : Start (frame x 10) i (static (outMap m) y) := by
  have a := route (f:=inMap) (y:=core (static (outMap m) y)) g
  rwa [inMap,Willow.unpack.encode] at a

theorem Turn.window (g : Turn x i m y) : Spruce.Window (read x) (older i) := g.begin.window

theorem Turn.command (g : Turn x i m y) :
    read x 29=older i ∧ Cedar.result (read x)=older i ∧ (Cedar.occupied (read x) ↔ older i=true) :=
  ⟨g.window.firstBit,g.window.lastBit,(Cedar.transcript g.window 0).2.2.2.2.2⟩

theorem Turn.output (g : Turn x i m y) : Held (orbit x 1) y (encode (m i)) := by
  have a := route (f:=outMap m) g.begin.output
  have h : frame (view (run (frame x 10) 23249) (-15856)) 10=orbit x 1 := by
    funext k
    rw [ten,ten,Fir.view_run,←run_add,Fir.view_run,←run_add,orbit,duration,shift]
    simp only [view]
    congr 1;omega
  rwa [h,outMap,undo.last] at a

theorem Turn.veto (g : Turn x (pair true r) m y) (e : Strike d j) :
    Held (view (change x d j duration) shift) y (encode (m (pair false r))) := by
  have l : 15977+d≤23379 := by rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have a := route (f:=outMap m) (g.begin.changed e)
  have h : edit (frame x 10) d j 23249=view (change x d j 23379) (-60) := by
    rw [edit,ten,change,show 23379=130+23249 by decide,show 15977+d=130+(15847+d) by omega,
      Alder.resume,Willow.view_change,show (-15913:Int)+↑j- -60= -15853+↑j by omega]
  have c : frame (view (view (change x d j 23379) (-60)) (-15856)) 10=
      view (change x d j duration) shift := by
    funext k
    rw [ten,Fir.view_run,Fir.view_run,change,←Pine.afterEdit _ _ _ l,duration,shift]
    simp only [view]
    congr 1;omega
  rwa [h,c,outMap,undo.last] at a

theorem read.actual (x : Row) : read x=view (run x 15977) (-15245) := by
  funext k
  rw [read,tape,guard,ten,Fir.view_run,←run_add]
  simp only [view]
  congr 1;omega

end Rule30.HiddenTile.Twig
