import Rule30.DoubleTapePentRewriteGap

/-!
The updated command feeds an arbitrary five-state payload on the
same orbit. Its result returns to the same physical station after
3209 + 11 k + 73 D ticks, leaving all subsequent loops available.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Rewrite
open Two.Feedback Control Routing.Op
open Quad (time cells)
set_option Elab.async false

structure Pass where
  distance : Nat
  digit : Bool
  device : Five.Device

namespace Pass

def drift (p : Pass) := 188+p.distance+6*p.device.cost
def period (p : Pass) := 3209+11*p.distance+73*p.device.cost
def date (p : Pass) := p.distance+1
def site (p : Pass) : Int := -3-↑p.distance
def tail (p : Pass) (y : Row) := Dense.load p.device.tape (supply p.drift y)
def make (p : Pass) (y : Row) := (spacer p.distance).load (pending p.digit (p.tail y))
def output (p : Pass) (b : Bool) := decode (p.device.action (packet b))
def next (p : Pass) (q : Bool) := p.output (p.digit ^^ q)
def front (p : Pass) (z : Row) := port (offset z p.distance) 5
def after (p : Pass) (z : Row) := Recurrent.frame (p.front z) p.device.cost
def change (p : Pass) (x : Row) := Recurrent.toggle (run x p.date) p.site

theorem lengths (p : Pass) :
    65+13*p.device.cost+(455+time p.drift)=p.period-p.date ∧
    97+19*p.device.cost+(611+cells p.drift)+p.distance=p.period-p.date := by
  unfold period drift date Quad.time Quad.cells
  omega

variable {p : Pass} {x y z : Row} {n : Nat} {b q : Bool}

theorem preserve (p : Pass) (h : Pins x n y) :
    Pins (p.make x) (p.period+n) (p.make y) := by
  rw [show p.period+n=(spacer p.distance).width+
      (96+(19*p.device.tape.length+(613+cells p.drift+n))) by
    simp only [spacer,period,drift,Quad.cells,Five.Device.cost];omega]
  exact Routing.Op.preserve (safe_gap _) (pending.pins _
    (Dense.pins p.device.safe (supply.pins p.drift h)))

structure Trace (p : Pass) (z y : Row) (b : Bool) : Prop where
  pin : z p.site=b
  tape : Down (offset z p.distance) (Dense.load (codes b) (p.tail y))
  issued : p.device.Live (p.front z) (supply p.drift y) (packet b)
  answer : Five.Held (p.after z) (supply p.drift y) (p.device.action (packet b))
  lower : Down (run z (p.period-p.date)) y
  phase : Mode (run z (p.period-p.date)) (p.output b)

theorem contact (p : Pass) (x : Row) : run (wait x p.distance) 1=offset (run x p.date) p.distance := by
  funext j
  unfold wait offset date
  rw [Recurrent.translate,run_add]

theorem launch (p : Pass) (z : Row) :
    p.front z=Five.Guarded.after (offset z p.distance) 65 97 := Three.Cards.port.ray _ _

theorem home (p : Pass) (z : Row) :
    Five.Guarded.after (p.after z) (455+time p.drift) (611+cells p.drift)=run z (p.period-p.date) := by
  rw [after,launch,Three.Cards.recurrent_after,Five.Guarded.after_after,Five.Guarded.after_after,
    ←Nat.add_assoc 65,←Nat.add_assoc 97,p.lengths.1]
  funext j
  unfold offset
  rw [Five.Guarded.after,shift,Ruler.frame,Recurrent.translate]
  have c := p.lengths.2
  congr 1 <;> omega

theorem accept (l : Down x (p.make y)) (m : Signal x q)
    (same : ∀ j≤p.site+1, j≠p.site → z j=run x p.date j) (pin : z p.site=b) :
    p.Trace z y b := by
  have h : Down x ((spacer p.distance).load (pending p.digit (p.tail y))) := l
  have c : ∀ j≤ -2, j≠ -3 → offset z p.distance j=run (wait x p.distance) 1 j := by
    intro j lo hj
    rw [contact]
    exact same (j-↑p.distance) (by unfold site;omega) (by unfold site;omega)
  obtain ⟨a,f⟩ := consume (far h) (reach h m) c pin
  have arrived : p.device.Live (p.front z) (supply p.drift y) (packet b) := f
  have done := p.device.run arrived
  have e := Pent.send (q:=p.output b) (d:=p.drift) (y:=y)
    (x:=p.after z) (by rw [output,encode_decode];exact done)
  dsimp only at e
  rw [home] at e
  exact ⟨pin,a,arrived,done,e.1,e.2⟩

theorem natural (l : Down x (p.make y)) (m : Signal x q) :
    p.Trace (run x p.date) y (p.digit ^^ q) := by
  apply accept l m (fun _ _ _ => rfl)
  have h : Down x ((spacer p.distance).load (load p.digit (Dense.load (codes false) (p.tail y)))) := l
  have r := written (far h) (reach h m)
  rw [contact] at r
  exact r

theorem one (p : Pass) (x : Row) (j : Int) : p.change x j≠run x p.date j ↔ j=p.site :=
  Recurrent.toggle_one _ _ _

theorem switched (l : Down x (p.make y)) (m : Signal x q) :
    p.Trace (p.change x) y (!(p.digit ^^ q)) := by
  apply accept l m
  · exact fun j _ e => if_neg e
  rw [change,Recurrent.toggle,if_pos rfl,(natural (p:=p) (y:=y) l m).pin]

theorem send (l : Down x (p.make y)) (m : Signal x q) :
    Down (run x p.period) y ∧ Mode (run x p.period) (p.next q) := by
  have t := natural (p:=p) (y:=y) l m
  rw [show p.period=p.date+(p.period-p.date) by unfold period date;omega,run_add]
  exact ⟨t.lower,t.phase⟩

end Pass

def toggle (k : Nat) (d : Bool) : Pass := ⟨k,d,Five.Device.skip⟩

theorem toggled (k : Nat) (d b : Bool) : (toggle k d).output b=phase b := by cases b <;> rfl

variable {x y : Row} {d q : Bool} {k : Nat}

theorem transfer (l : Down x ((toggle k d).make y)) (m : Signal x q) :
    Down (run x (3209+11*k)) y ∧ Mode (run x (3209+11*k)) (phase (d ^^ q)) := by
  have e := Pass.send (p:=toggle k d) l m
  rw [Pass.next,toggled] at e
  exact e

theorem inverted (l : Down x ((toggle k d).make y)) (m : Signal x q) :
    let z := run (Recurrent.toggle (run x (k+1)) (-3-↑k)) (3208+10*k)
    Down z y ∧ Mode z (phase (!(d ^^ q))) := by
  have e := Pass.switched (p:=toggle k d) l m
  have h := e.phase
  have u := e.lower
  have r : (toggle k d).period-(toggle k d).date=3208+10*k := by
    change 3209+11*k+0-(k+1)=_
    omega
  rw [toggled,r] at h
  rw [r] at u
  exact ⟨u,h⟩

def choose (k : Nat) (d : Bool) (f : Bool → State) : Pass :=
  ⟨k,d,Five.Device.map (fun s => encode (f (decide (s=3))))⟩

theorem choose_period (k : Nat) (d : Bool) (f : Bool → State) : (choose k d f).period=3939+11*k := by
  unfold Pass.period choose
  rw [Five.Device.cost_map]
  change 3209+11*k+73*10=_
  omega

theorem choose_output (k : Nat) (d : Bool) (f : Bool → State) (b : Bool) :
    (choose k d f).output b=f b := by
  unfold Pass.output choose
  rw [Five.Device.apply_map,decode_encode]
  cases b <;> rfl

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Rewrite
