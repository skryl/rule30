import Rule30.DoubleRelayKillPinWire
import Rule30.DoubleTapePentRewritePass

/-!
A choice from a five-state table rewrites a fresh command
across a blank gap. The return of the second device is aligned
to the original station, with the entire next program intact.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin
open Two.Feedback Control Routing.Op
set_option Elab.async false

structure Meet where
  test : State → Bool
  gap : Nat
  digit : Bool
  goal : Bool → State

namespace Meet
def first (p : Meet) := table (fun q => act (p.test q))
def second (p : Meet) := Rewrite.choose (p.gap+309) p.digit p.goal
def far (p : Meet) (y : Row) :=
  (Rewrite.spacer p.gap).load (Rewrite.pending p.digit (p.second.tail y))
def make (p : Meet) (y : Row) :=
  Pent.unpack (Dense.load p.first.device.tape (Spur.load (Spur.sync (p.far y))))
def next (p : Meet) (q : State) := p.goal (p.digit ^^ p.test q)
def date (p : Meet) := 680+p.gap
def site (p : Meet) : Int := -312-↑p.gap
def period (p : Meet) := 7708+11*p.gap
def change (p : Meet) (x : Row) := Recurrent.toggle (run x p.date) p.site

variable {p : Meet} {x y z r : Row} {s : State} {q b : Bool} {n : Nat}

theorem preserve (p : Meet) (h : Pins x n y) :
    Pins (p.make x) (p.period+n) (p.make y) := by
  have v := Pent.unpack.pins (Dense.pins p.first.device.safe (Spur.preserve (Spur.syncPins (Routing.Op.preserve
    (Rewrite.safe_gap p.gap) (Rewrite.pending.pins p.digit (Dense.pins p.second.device.safe
    (supply.pins p.second.drift h)))))))
  have a : p.first.device.tape.length=10 := Five.Device.cost_map _
  have c : p.second.device.tape.length=10 := Five.Device.cost_map _
  have d : p.second.drift=557+p.gap := by
    rw [Rewrite.Pass.drift,Five.Device.cost,c]
    change 188+(p.gap+309)+6*10=_
    omega
  have d' : Quad.cells p.second.drift=808+9*(557+p.gap) := by rw [d];rfl
  have w : (Rewrite.spacer p.gap).width=2*p.gap := rfl
  rw [a,c,d',w] at v
  intro i lo hi
  exact v i (by unfold period at lo;omega) hi

theorem ready (l : Down x (p.make y)) (m : Mode x s) :
    Spur.Ready (run x 659) (Spur.sync (p.far y)) ∧ run x 659 (-303)=p.test s :=
  Spur.tableReady (g:=fun q => act (p.test q))
    (release (y:=Dense.load p.first.device.tape (Spur.load (Spur.sync (p.far y)))) l m) rfl

private theorem launched (h : Spur.Ready r (Spur.sync (p.far y))) :
    Down (Rewrite.offset (run r 20) 309) (p.far y) ∧
      Rewrite.Signal (Rewrite.offset (run r 20) 309) (r (-303)) := by
  obtain ⟨l,a,g⟩ := h.align
  refine ⟨?_,a,g⟩
  intro i hi
  rw [shift,Rewrite.offset,show i+ -2-↑(309:Nat)=i+ -311 by omega]
  exact l i hi

private theorem translated (x : Row) (k t : Nat) (j : Int) :
    run (Rewrite.offset x k) t j=run x t (j-↑k) := Recurrent.translate x t k j

theorem converge (h : Spur.Ready r (Spur.sync (p.far y))) (t : Nat) (ht : t≤p.gap) :
    run r (20+t) (-313-2*p.gap+t)=p.digit ∧
    run r (20+t) (-311-↑t)=r (-303) ∧ run r (20+t) (-310-↑t)=true ∧
    ∀ i : Int, -313-2*p.gap+t<i → i< -311-↑t → run r (20+t) i=false := by
  obtain ⟨l,m⟩ := launched h
  obtain ⟨a,⟨b,c⟩,d⟩ := Rewrite.converge
    (y:=Dense.load (Rewrite.codes false) (p.second.tail y)) (d:=p.digit) l m ht
  simp only [Rewrite.wait,translated,Rewrite.offset,←run_add] at a b c d
  rw [show -4-2*(p.gap:Int)+t-↑(309:Nat)= -313-2*p.gap+t by omega] at a
  rw [show -2-(t:Int)-↑(309:Nat)= -311-t by omega] at b
  rw [show -1-(t:Int)-↑(309:Nat)= -310-t by omega] at c
  refine ⟨a,b,c,fun i lo hi => ?_⟩
  have f := d (i+309) (by omega) (by omega)
  rwa [show i+309-↑(309:Nat)=i by omega] at f

private theorem offset (p : Meet) (r : Row) :
    run (Rewrite.wait (Rewrite.offset (run r 20) 309) p.gap) 1=
      Rewrite.offset (run r (21+p.gap)) p.second.distance := by
  funext i
  simp only [Rewrite.wait,translated,Rewrite.offset,←run_add]
  rw [show 20+(p.gap+1)=21+p.gap by omega]
  change _=run r (21+p.gap) (i-↑(p.gap+309:Nat))
  congr 1;omega

theorem high (h : Spur.Ready r (Spur.sync (p.far y))) :
    run r (21+p.gap) p.site=(p.digit ^^ r (-303)) := by
  obtain ⟨l,m⟩ := launched h
  have a := Rewrite.written (d:=p.digit) (y:=Dense.load (Rewrite.codes false) (p.second.tail y))
    (Rewrite.far l) (Rewrite.reach l m)
  rw [offset,Rewrite.offset,show -3-(p.second.distance:Int)=p.site by
    change (-3:Int)-↑(p.gap+309:Nat)= -312-↑p.gap;omega] at a
  exact a

theorem receive (h : Spur.Ready r (Spur.sync (p.far y)))
    (same : ∀ j≤p.site+1, j≠p.site → z j=run r (21+p.gap) j)
    (pin : z p.site=b) : p.second.Trace z y b := by
  obtain ⟨l,m⟩ := launched h
  have c : ∀ j≤ -2, j≠ -3 → Rewrite.offset z p.second.distance j=
      run (Rewrite.wait (Rewrite.offset (run r 20) 309) p.gap) 1 j := by
    intro j lo hi
    rw [offset]
    exact same (j-↑(p.gap+309:Nat)) (by unfold site;omega) (by unfold site;omega)
  have a : Rewrite.offset z p.second.distance (-3)=b := by
    rw [Rewrite.offset,show -3-(p.second.distance:Int)=p.site by
      change (-3:Int)-↑(p.gap+309:Nat)= -312-↑p.gap;omega,pin]
  obtain ⟨e,f⟩ := Rewrite.consume (y:=p.second.tail y) (d:=p.digit)
    (Rewrite.far l) (Rewrite.reach l m) c a
  have v : p.second.device.Live (p.second.front z) (supply p.second.drift y)
      (Rewrite.packet b) := f
  have u := p.second.device.run v
  have w := Pent.send (q:=p.second.output b) (d:=p.second.drift) (y:=y)
    (x:=p.second.after z) (by rw [Rewrite.Pass.output,encode_decode];exact u)
  dsimp only at w
  rw [Rewrite.Pass.home] at w
  exact ⟨a,e,v,u,w.1,w.2⟩

theorem finish (t : p.second.Trace z y b) :
    Down (run z (p.period-p.date)) y ∧ Mode (run z (p.period-p.date)) (p.goal b) := by
  have a : p.second.period-p.second.date=p.period-p.date := by
    rw [second,Rewrite.choose_period,Rewrite.Pass.date]
    change 3939+11*(p.gap+309)-(p.gap+309+1)=_
    unfold period date;omega
  have e := t.phase
  have l := t.lower
  rw [a] at e l
  rw [second,Rewrite.choose_output] at e
  exact ⟨l,e⟩

theorem transmit (h : Spur.Ready r (Spur.sync (p.far y))) :
    p.second.Trace (run r (21+p.gap)) y (p.digit ^^ r (-303)) :=
  receive h (fun _ _ _ => rfl) (high h)

theorem answer (h : Spur.Ready r (Spur.sync (p.far y))) :
    Down (run r (p.period-659)) y ∧
      Mode (run r (p.period-659)) (p.goal (p.digit ^^ r (-303))) := by
  have e := finish (transmit h)
  rwa [←run_add,show 21+p.gap+(p.period-p.date)=p.period-659 by unfold period date;omega] at e

theorem sent (l : Down x (p.make y)) (m : Mode x s) :
    p.second.Trace (run x p.date) y (p.digit ^^ p.test s) := by
  obtain ⟨h,a⟩ := ready l m
  have e := transmit h
  rwa [←run_add,a,show 659+(21+p.gap)=p.date by unfold date;omega] at e

theorem send (l : Down x (p.make y)) (m : Mode x s) :
    Down (run x p.period) y ∧ Mode (run x p.period) (p.next s) := by
  have e := finish (sent l m)
  rwa [←run_add,show p.date+(p.period-p.date)=p.period by unfold period date;omega] at e

theorem changed (l : Down x (p.make y)) (m : Mode x s) :
    p.second.Trace (p.change x) y (!(p.digit ^^ p.test s)) := by
  obtain ⟨h,a⟩ := ready l m
  apply receive h
  · intro j _ g
    rw [change,Recurrent.toggle,if_neg g,←run_add,show 659+(21+p.gap)=p.date by unfold date;omega]
  rw [change,Recurrent.toggle,if_pos rfl]
  have f := high h
  rw [a,←run_add,show 659+(21+p.gap)=p.date by unfold date;omega] at f
  rw [f]

theorem rerouted (l : Down x (p.make y)) (m : Mode x s) :
    let z := run (toggle (run x 659)) (p.period-659)
    Down z y ∧ Mode z (p.goal (!(p.digit ^^ p.test s))) := by
  obtain ⟨h,a⟩ := ready l m
  have f := answer h.changed
  rw [show toggle (run x 659) (-303)=(!p.test s) by rw [toggle,Recurrent.toggle,if_pos rfl,a],
    show (p.digit ^^ (!p.test s))=(!(p.digit ^^ p.test s)) by
      cases p.digit <;> cases p.test s <;> decide] at f
  exact f

end Meet
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin
