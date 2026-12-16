import Rule30.MovingReelMarchPivotRead

/-!
One complete insertion, optional waits, controlled read and
lossless return. A diagnostic reversal at the last command cell
also preserves the complete following program.
-/
namespace Rule30.MovingReel.March.Pivot
open Echo (Has Agree route through)
open Triple (passes)
open ForwardLoom.Braid (view view_run)

structure Op where
  bit : Bool
  delay : Nat

def ticks (u : Op) := 371+52*u.delay
def offset (u : Op) := 169+26*u.delay
def install (u : Op) (p : Row) :=
  route (passes 2) (Ray.line (enter u.bit)
    (route (passes 4) (route (passes (2*u.delay)) (route (passes 2) (load p)))))

def loaded (z : Row) := view (run z 165) (-94)
def hold (z : Row) (k : Nat) := station (loaded z) (2*k)
def press (z : Row) (u : Op) := station (hold z u.delay) 2
def issue (z : Row) (u : Op) := sense (press z u)
def advance (z : Row) (u : Op) := view (run z (ticks u)) (-(offset u:Int))

variable {p z r t : Row} {x y : Bool} {k : Nat} {u : Op}

theorem close (h : Agree r t k) : Agree (load r) (load t) (k+21) := by
  have g : Agree (view (head r false) (-13)) (view (head t false) (-13)) k := by
    intro j l a
    have e := through h (orders false)
    rw [show (orders false).length=5 from rfl] at e
    exact e _ (by omega) (by omega)
  have f := Ray.close g ray
  intro j l s
  rw [load,load,pad,pad]
  split
  · rfl
  exact f _ (by omega) (by omega)

theorem contracts (h : Agree r t k) (u : Op) :
    Agree (install u r) (install u t) (k+1) := by
  have e := through (Ray.close (through (through (through (close h)
    (passes 2)) (passes (2*u.delay))) (passes 4)) (enter u.bit)) (passes 2)
  exact fun j l a=>e j (by omega) a

theorem prepared (w : Echo.West z (install u p)) (h : Has z (Duo.live x y)) :
    Echo.West (loaded z) (route (passes (2*u.delay)) (route (passes 2) (load p))) ∧
    Has (loaded z) (triple u.bit x y) := by
  let f := route (passes (2*u.delay)) (route (passes 2) (load p))
  have a := Pack.prepare x y (p:=Ray.line (enter u.bit) (route (passes 4) f)) w h
  have g := Ray.cross (align u.bit x y) a.1 a.2
  have s := store u.bit x y g.1 g.2
  rw [show station (Ray.after (station z (passes 2).length) (enter u.bit)) (passes 4).length=loaded z by
    funext j
    rw [station,Ray.after,station,view_run,view_run,view_run,loaded,view,view,view,view,
      ←run_add,←run_add,enter]
    change run z 165 (position 2+((9:Int)-25+(position 4+j)))=run z 165 (-94+j)
    rw [show position 2+((9:Int)-25+(position 4+j))= -94+j by unfold position;omega]] at s
  exact s

theorem waiting (w : Echo.West z (install u p)) (h : Has z (Duo.live x y)) (l : k≤u.delay) :
    Has (hold z k) (triple u.bit x y) := by
  have e := prepared w h
  rw [show passes (2*u.delay)=passes (2*k)++passes (2*(u.delay-k)) by
    unfold passes
    rw [List.replicate_append_replicate,show 2*k+2*(u.delay-k)=2*u.delay by omega],
    route,List.foldr_append] at e
  have f := Triple.hold (key u.bit x y) (mid u.bit x y) (high u.bit x y) k
    (p:=route (passes (2*(u.delay-k))) (route (passes 2) (load p))) e.1 e.2
  rw [passes,List.length_replicate] at f
  exact f.2

theorem stored (w : Echo.West z (install u p)) (h : Has z (Duo.live x y)) :
    Echo.West (press z u) (load p) ∧ Has (press z u) (wide u.bit x y) := by
  have e := prepared w h
  have f := Triple.hold (key u.bit x y) (mid u.bit x y) (high u.bit x y) u.delay e.1 e.2
  rw [passes,List.length_replicate] at f
  exact expand u.bit x y f.1 f.2

theorem commandRow (z : Row) (u : Op) :
    issue z u=view (run z (241+52*u.delay)) (-104-26*(u.delay:Int)) := by
  funext j
  rw [issue,sense,press,hold,station,station,loaded,view_run,view_run,view_run,
    view_run,view_run,view_run,view,view,view,view,view,←run_add,←run_add,←run_add,
    show 165+(26*(2*u.delay)+(26*2+24))=241+52*u.delay by omega,
    show (-94:Int)+(position (2*u.delay)+(position 2+(16+j)))= -104-26*(u.delay:Int)+j by
      unfold position;omega]

theorem afterIssue (z : Row) (u : Op) : station (issue z u) 5=advance z u := by
  funext j
  rw [commandRow,station,view_run,advance,view,view,view,←run_add,
    show 241+52*u.delay+26*5=ticks u by unfold ticks;omega,
    show (-104:Int)-26*(u.delay:Int)+(position 5+j)= -(offset u:Int)+j by
      unfold offset position;omega]

theorem round (w : Echo.West z (install u p)) (h : Has z (Duo.live x y)) :
    Echo.West (advance z u) p ∧
    Has (advance z u) (Duo.live (out u.bit x y).1 (out u.bit x y).2) := by
  have e := stored w h
  rw [←afterIssue]
  exact returns e.1 e.2

end Rule30.MovingReel.March.Pivot
