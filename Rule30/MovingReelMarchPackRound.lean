import Rule30.MovingReelMarchPackRun

/-!
Two return routes. The short one writes the AND or NAND of the
operands beside the installed bit. The longer one preserves both
operands through a reversible transformation.
-/
namespace Rule30.MovingReel.March.Pack
open Echo (Has Agree route through)
open Triple (passes record)
open ForwardLoom.Braid (view view_run)

structure Op where
  bit : Bool
  deep : Bool
  delay : Nat

def out (u : Op) (x y : Bool) :=
  if u.deep then (left u.bit x y,right u.bit x y) else (u.bit ^^ (x && y),u.bit)

def ticks (u : Op) := 163+52*u.delay+if u.deep then 128 else 96
def offset (u : Op) := 102+26*u.delay+if u.deep then travel u.bit else 29
def advance (z : Row) (u : Op) := view (run z (ticks u)) (-(offset u:Int))

def tail (u : Op) (p : Row) := if u.deep then read u.bit p else fast p
def install (u : Op) (p : Row) := write u.bit (route (passes (2*u.delay)) (tail u p))

def hold (z : Row) (k : Nat) := station (loaded z) (2*k)
def ports (z : Row) (k : Nat) := Triple.triple (hold z k)

variable {p z r t : Row} {a x y : Bool} {k : Nat} {u : Op}

theorem contracts (h : Agree r t k) (u : Op) :
    Agree (install u r) (install u t) (k+1) := by
  have g : Agree (tail u r) (tail u t) k := by
    unfold tail
    split
    · have e := Ray.close (through h (passes 4)) (pull u.bit)
      exact fun j l b=>e j (by omega) b
    have e := Duo.close (through h Duo.take)
    exact fun j l b=>e j (by omega) b
  have e := through (Ray.close (through (through g (passes (2*u.delay))) (passes 4))
    (push u.bit)) (passes 2)
  rw [show (passes 2).length=2 from rfl] at e
  exact fun j l b=>e j (by omega) b

theorem waiting (w : Echo.West z (install u p)) (h : Has z (Duo.live x y)) (l : k≤u.delay) :
    Echo.West (hold z k) (route (passes (2*(u.delay-k))) (tail u p)) ∧
    Has (hold z k) (record u.bit (!y) (!x)) := by
  have e := append (a:=u.bit) (p:=route (passes (2*u.delay)) (tail u p)) w h
  rw [show passes (2*u.delay)=passes (2*k)++passes (2*(u.delay-k)) by
    unfold passes
    rw [List.replicate_append_replicate,show 2*k+2*(u.delay-k)=2*u.delay by omega],
    route,List.foldr_append] at e
  have v := Triple.hold u.bit (!y) (!x) k
    (p:=route (passes (2*(u.delay-k))) (tail u p)) e.1 e.2
  rw [passes,List.length_replicate] at v
  exact v

theorem controls (w : Echo.West z (install u p)) (h : Has z (Duo.live x y)) (l : k≤u.delay) :
    ports z k=(u.bit,u.bit ^^ x ^^ y,if u.bit then !y else !x) := by
  rw [ports,Triple.observe (waiting w h l).2]
  cases u.bit <;> cases x <;> cases y <;> rfl

theorem round (w : Echo.West z (install u p)) (h : Has z (Duo.live x y)) :
    Echo.West (advance z u) p ∧ Has (advance z u) (Duo.live (out u x y).1 (out u x y).2) := by
  have g := waiting w h (Nat.le_refl u.delay)
  rw [Nat.sub_self,Nat.mul_zero,
    show route (passes 0) (tail u p)=tail u p from rfl,tail] at g
  by_cases l : u.deep=true
  · rw [if_pos l] at g
    have e := pop g.1 g.2
    rw [show result u.bit (hold z u.delay)=advance z u by
      funext j
      rw [result,hold,station,loaded,view_run,view_run,view_run,advance,view,view,view,view,
        ←run_add,←run_add,ticks,offset,if_pos l,if_pos l,
        show 163+(26*(2*u.delay)+128)=163+52*u.delay+128 by omega]
      rw [show (-102:Int)+(position (2*u.delay)+(-(travel u.bit:Int)+j))=
        -(↑(102+26*u.delay+travel u.bit:Nat):Int)+j by unfold position;omega]] at e
    rw [out,if_pos l]
    exact e
  rw [if_neg l] at g
  have e := branch g.1 g.2
  rw [show short (hold z u.delay)=advance z u by
    funext j
    rw [short,hold,station,loaded,view_run,view_run,view_run,advance,view,view,view,view,
      ←run_add,←run_add,ticks,offset,if_neg l,if_neg l,
      show 163+(26*(2*u.delay)+96)=163+52*u.delay+96 by omega]
    rw [show (-102:Int)+(position (2*u.delay)+(-29+j))=
      -(↑(102+26*u.delay+29:Nat):Int)+j by unfold position;omega]] at e
  rw [out,if_neg l]
  exact e

end Rule30.MovingReel.March.Pack
