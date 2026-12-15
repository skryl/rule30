import Rule30.DoubleTapePentTable

/-!
A single bit on the same physical pin every 6201 ticks controls
either of the two generators used by the Barrington compiler.
Switching that bit after release preserves the whole unread tape.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent
open Two.Feedback
open Recurrent (toggle translate)
set_option Elab.async false

def literal (b : Bool) : Loop := ⟨(Five.Device.ask b).seq (Five.Device.key 1)⟩

theorem literal_code (b : Bool) :
    (literal b).device.tape=[Five.code b,140453,140453,140453,140453] := rfl

theorem literal_period (b : Bool) : (literal b).period=6201 := rfl

theorem literal_next (b : Bool) (q : State) :
    (literal b).next q=label (Five.act b (label q)) := by decide +revert +kernel

def changed (x : Row) := toggle (run x 533) (-249)

theorem one (x : Row) (j : Int) : changed x j≠run x 533 j ↔ j= -249 :=
  Recurrent.toggle_one _ _ _

def exposed (x : Row) : Row := fun j => x (j-248)

theorem atPort (x : Row) : port x 41=exposed (run x 533) := by
  rw [at533]
  funext j
  rw [Five.Guarded.after,shift,Ruler.frame,exposed]
  congr 1 <;> omega

theorem altered (x : Row) : toggle (port x 41) (-1)=exposed (changed x) := by
  rw [atPort]
  funext j
  simp only [changed,exposed,toggle,show (j-248= -249)=(j= -1) by apply propext;omega]

variable {x y : Row} {q : State} {b : Bool} {p : Loop}

theorem Loop.finish (h : p.device.Live (exposed x) (supply p.drift y) (label q)) :
    Down (run x (p.period-533)) y ∧ Mode (run x (p.period-533)) (p.next q) := by
  have a := Loop.absorb (p:=p) (p.device.run h)
  dsimp only at a
  have hit :
      Five.Guarded.after (Recurrent.frame (exposed x) p.device.tape.length)
        (455+Quad.time p.drift) (611+Quad.cells p.drift)=run x (p.period-533) := by
    have l := p.lengths
    unfold Five.Device.cost at l
    rw [Three.Cards.recurrent_after,Five.Guarded.after_after,
      show 13*p.device.tape.length+(455+Quad.time p.drift)=p.period-533 by omega]
    funext j
    unfold exposed
    rw [Five.Guarded.after,shift,Ruler.frame,translate]
    congr 1 <;> omega
  rw [hit] at a
  exact a

theorem pin (l : Down x ((literal b).make y)) (h : Mode x q) :
    run x 533 (-249)=b := by
  have a := Loop.released (p:=literal b) l h
  unfold literal at a
  have f := a.front.1
  rw [atPort,exposed] at f
  exact f

theorem switched (l : Down x ((literal b).make y)) (h : Mode x q) :
    let z := run (changed x) 5668
    Down z y ∧ Mode z (label (Five.act (!b) (label q))) := by
  have a := Loop.released (p:=literal b) l h
  unfold literal at a
  have f := a.front.2
  rw [altered] at f
  have t := Loop.finish (p:=literal (!b)) (q:=q) (y:=y) f
  rw [literal_next,literal_period] at t
  exact t

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent
