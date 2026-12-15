import Rule30.ForwardLoomTollRelay

/-! A second stage beginning at the common rendezvous. The initial
backward extension is only through the incoming tap. -/
namespace Rule30.ForwardLoom.Toll
open HiddenTile
open Sieve
open Fir (view)
open Quick.Seven.Library.Steer.Back (repair restore)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)

structure Port where
  q : Clock
  k : Nat
  t : Nat
  vs : List Mirror.Test
  room : vs.length≤Mirror.count vs
  r : Relay
  align : r.out=Gate.pin vs.length
  order : Nat
  speed : q.P=2^order

namespace Port
variable (p : Port)

def join := p.t+p.r.wait
def date := Gate.date p.vs.length p.join
def site := Elm.site p.date
def point := p.r.tap-p.site
def ray := p.point-↑p.t
def drift := p.q.tap p.k-p.ray
def feed := view p.q.x (p.q.tap p.k-(p.r.tap-↑p.t))
def west := Gate.panel (fun _ => false) p.vs
def base := repair p.feed p.t (p.r.tap-1) (p.r.panel (run p.feed p.t) p.west)
def physical := view p.base p.site
def sample := run p.base p.t p.r.tap
def edit := Alder.change p.physical p.t p.point

theorem prepared :
    run p.base p.t=p.r.panel (run p.feed p.t) p.west ∧
    ∀ u≤p.t, ∀ i>p.r.tap-1-↑p.t+↑u, run p.base u i=run p.feed u i := by
  apply restore
  exact fun i l => p.r.above _ _ (by omega)

theorem ready : p.r.Ready (run p.base p.t) p.west := by
  rw [p.prepared.1]
  exact p.r.ready _ _

theorem pass {x : Row} (f : p.r.Ready x p.west) :
    Gate.Ready (run x p.r.wait) p.vs ∧ run x p.r.wait (Gate.pin p.vs.length)=x p.r.tap := by
  refine ⟨?_,p.align ▸ f.relay⟩
  intro i hi
  rw [f.restore _ (by rw [p.align];exact hi),west,Gate.lower _ _ _ hi]

theorem admitted : Gate.Ready (run p.base p.join) p.vs ∧
    run p.base p.join (Gate.pin p.vs.length)=p.sample := by
  rw [join,run_add]
  exact p.pass p.ready

theorem output : Elm.Output (run p.base) p.date (Gate.value p.vs p.sample) := by
  have z := p.admitted.1.output p.room
  rw [p.admitted.2] at z
  exact z

theorem actual : run p.physical p.t p.point=p.sample := by
  rw [physical,Fir.view_run,view,point,show p.site+(p.r.tap-p.site)=p.r.tap by omega]
  rfl

theorem delivered : run p.physical p.join (Gate.pin p.vs.length-p.site)=p.sample := by
  rw [physical,Fir.view_run,view,
    show p.site+(Gate.pin p.vs.length-p.site)=Gate.pin p.vs.length by omega]
  exact p.admitted.2

theorem response : Mirror.Report (run p.physical) p.date (Gate.value p.vs p.sample) := by
  have z := p.admitted.1.signal p.room
  rw [p.admitted.2] at z
  exact z

theorem left : Gate.Left p.physical := by
  intro i hi
  have z := p.output.clock (u:=0) (j:=i) (by omega) (by omega)
  rw [Int.natCast_zero,Int.mul_zero,Int.zero_add] at z
  exact z

theorem interval : p.t≤p.join ∧ p.join≤p.date ∧ 101≤p.date := by
  unfold date Gate.date join
  omega

theorem positive : 0<p.r.tap := by
  have z := Gate.bound p.vs.length
  have e := p.r.range.1
  rw [p.align] at e
  unfold Relay.tap
  omega

theorem nonnegative : 0≤p.ray := by
  have z := Elm.range p.date
  have a := p.positive
  have g := p.interval
  unfold ray point site
  omega

theorem initial (i : Int) (l : p.ray≤i) : p.physical i=p.q.x (i+p.drift) := by
  have a : p.r.tap-1-↑p.t+↑(0:Nat)<p.site+i := by
    unfold ray point at l
    omega
  have z : p.base (p.site+i)=p.feed (p.site+i) := p.prepared.2 0 (by omega) _ a
  rw [physical,view,z,feed,view,drift,ray,point]
  congr 1
  omega

end Port
end Rule30.ForwardLoom.Toll
