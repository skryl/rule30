import Rule30.ForwardLoomSieveStock
import Rule30.QuickLibrarySteerBack
import Rule30.CompassQueueFlareFocusSchedule

/-! A single initial row, with a Queue launch above the contact
ray and a finite receiver beneath it. The entire upper half in
the moving frame is preserved at every time. -/
namespace Rule30.ForwardLoom.Sieve.Gate
open HiddenTile
open Fir (view)
open Ruler (frame)
open Quick.Seven.Library.Steer.Back (repair restore)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Flare.Focus (origin)

structure Layout where
  q : Clock
  k : Nat
  t : Nat
  vs : List Mirror.Test
  room : vs.length≤Mirror.count vs
  order : Nat
  speed : q.P=2^order

namespace Layout
variable (p : Layout)

def n := p.vs.length
def point := cell p.n p.t
def ray := p.point-↑p.t
def drift := p.q.tap p.k-p.ray
def summit := p.q.d-p.drift
def feed := view p.q.x (p.q.tap p.k-(pin p.n-↑p.t))
def base := repair p.feed p.t (pin p.n-1) (panel (run p.feed p.t) p.vs)
def physical := board p.base p.n p.t
def sample := run p.base p.t (pin p.n)
def edit := Alder.change p.physical p.t p.point

theorem prepared :
    run p.base p.t=panel (run p.feed p.t) p.vs ∧
    ∀ u≤p.t, ∀ i>pin p.n-1-↑p.t+↑u, run p.base u i=run p.feed u i := by
  apply restore
  exact fun i l => above _ _ (by unfold n at l;omega)

theorem ready : Ready (run p.base p.t) p.vs := by
  rw [p.prepared.1]
  exact loaded _ _

theorem actual : run p.physical p.t p.point=p.sample := by
  rw [physical,board,Fir.view_run,view,point,cell,
    show Elm.site (date p.n p.t)+(pin p.n-Elm.site (date p.n p.t))=pin p.n by omega]
  rfl

theorem response : Mirror.Report (run p.physical) (date p.n p.t) (value p.vs p.sample) :=
  p.ready.signal p.room

theorem intervention : Mirror.Report p.edit (date p.n p.t) (value p.vs (!p.sample)) :=
  p.ready.veto p.room

theorem left : Left p.physical := by
  intro i hi
  have z := (p.ready.output p.room).clock (u:=0) (j:=i) (by omega) (by omega)
  rw [Int.natCast_zero,Int.mul_zero,Int.zero_add] at z
  exact z

theorem range : 0≤p.ray ∧ p.ray≤p.summit := by
  have z := Elm.range (date p.n p.t)
  have e := bound p.n
  have l : p.t≤date p.n p.t := by unfold date;omega
  unfold summit drift ray point cell Clock.tap
  omega

theorem initial (i : Int) (l : p.ray≤i) : p.physical i=p.q.x (i+p.drift) := by
  have a : pin p.n-1-↑p.t+↑(0:Nat)<Elm.site (date p.n p.t)+i := by
    unfold ray point cell at l
    omega
  have z : p.base (Elm.site (date p.n p.t)+i)=p.feed (Elm.site (date p.n p.t)+i) :=
    p.prepared.2 0 (by omega) _ a
  rw [physical,board,view,z,feed,view,drift,ray,point,cell]
  congr 1
  omega

theorem trace (u : Nat) (i : Int) (l : p.ray≤i) :
    frame p.physical u i=frame p.q.x u (i+p.drift) := by
  have e : ∀ j≥p.ray,p.physical j=view p.q.x p.drift j := by
    intro j hj
    rw [p.initial j hj,view,Int.add_comm]
  rw [Ruler.same e _ _ l,frame,Fir.view_run,view,frame]
  congr 1
  omega

theorem received : p.sample=frame p.q.x p.t (p.q.tap p.k) := by
  have z := p.trace p.t p.ray (Int.le_refl _)
  rw [show p.ray+p.drift=p.q.tap p.k by unfold drift;omega,
    frame,ray,Int.sub_add_cancel,p.actual] at z
  exact z

theorem blank (m : Int) (h : origin p.q m) (i : Int) (g : m-p.drift≤i) :
    p.physical i=false := by
  rw [p.initial i (by have z := p.range;have e := h.1;unfold summit at *;omega)]
  exact h.2 _ (by omega)

end Layout
end Rule30.ForwardLoom.Sieve.Gate
