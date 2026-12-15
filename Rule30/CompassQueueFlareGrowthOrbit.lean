import Rule30.CompassQueueFlareGrowthSwitch
import Rule30.CompassQueueFlareCoupleTest

/-! Both decisions take place on the same row. The physical switch
runs on its own fixed timetable. The moving launch reader can take
much longer and is an independent way to establish the decision. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth.Orbit
open Pulse (Word)
open CTS (next)
open Prefix (alarm)
open ForwardLoom.Switch (build applyTo Command)
open Wires (commands ops)

def code := Couple.code program ops (fun _ => .third)
def clock (w : Word) := Couple.clock program (ops w) .third w
def site (n : Nat) : Int := 18+10868*↑n

variable (w : Word)

theorem installed : code.row w=(clock w).x := Couple.installed ..

theorem place : ForwardLoom.Switch.Couple.cut (ops w)=site w.length := by
  unfold ForwardLoom.Switch.Couple.cut ForwardLoom.Toggle.atSite Flare.site
    ForwardLoom.Switch.base ForwardLoom.Switch.front ForwardLoom.Switch.coast site
  rw [Wires.count]
  omega

theorem initial (c : Word) (h : c.length≤w.length) :
    Couple.accepts program (site w.length) w.length (code.row w) c=true ↔ c=w := by
  rw [←place,code,Couple.encoded]
  exact Couple.initialTape _ _ _ _ _ h

theorem loaded : (clock w).Loaded program := Couple.loaded ..

theorem running (t : Nat) (i : Int) :
    (clock w).row t i=run (code.row w) (1024*t) (i+↑(1024*t:Nat)) := by
  rw [installed]
  rfl

theorem command (i : Nat) (h : Focus.Path.live program w (i+1)) :
    let c := clock w
    let n := Focus.Path.elapsed program w i
    let s := atStep w i
    c.State s n ∧ c.parse (c.row n) (3*i) s.tape=true ∧
      ∃ t,0<t ∧ (∀ v,c.RawMove [6,4,0,0] (c.row n) v ↔ v=t) ∧
        n+t=Focus.Path.elapsed program w (i+1) ∧ c.State (next s) (n+t) :=
  Focus.Path.move (loaded w) rfl h

theorem observe (u v : List Command) (h : commands w=u++v) :
    let i := ForwardLoom.Toggle.atSite
      (ForwardLoom.Switch.front (ForwardLoom.Switch.coast (4*w.length)) (build v))
    let y := run (code.row w) (312*u.length)
    y (i+4)=decide (u.foldl applyTo .third=.first) ∧
    y (i+2)=decide (u.foldl applyTo .third=.third) := by
  rw [code,Couple.encoded,Couple.board,←Wires.count,ops,h]
  exact ForwardLoom.Switch.observe u v (ForwardLoom.Switch.Couple.ready _ .third _)

theorem detected :
    Halts next target.marked (begin w) ↔ alarm.eventually (code.row w) := by
  rw [Classify.language,code,Couple.detector,ops,ForwardLoom.Switch.effect,Wires.choice]

theorem answer :
    alarm.eventually (code.row w) ↔ ∃ i,(clock w).RawReport [6,4,0,0] 3 i 0 :=
  (detected w).symm.trans (Couple.interpreter w target ops (fun _ => .third))

theorem earliest (h : Halts next target.marked (begin w)) :
    first (code.row w) (21736*w.length+16) := by
  rw [code,Couple.encoded]
  have a : (ops w).foldl ForwardLoom.Switch.act .third=.first := by
    rw [ops,ForwardLoom.Switch.effect,Wires.choice]
    exact (Classify.language w).mp h
  have e := (ForwardLoom.Switch.Couple.report _ _ (Couple.upper program (ops w) w)).1 a
  rw [Wires.count,show 5434*(4*w.length)+16=21736*w.length+16 by omega] at e
  exact e

theorem quiet (h : ¬Halts next target.marked (begin w)) :
    ∀ t, ¬alarm.fires (run (code.row w) t) :=
  fun _ g => h ((detected w).mpr ⟨_,g⟩)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth.Orbit
