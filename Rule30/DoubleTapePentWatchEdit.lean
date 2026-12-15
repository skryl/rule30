import Rule30.DoubleTapePentWatchPin

/-! A write at the exposed command pin can change the next return.
No disabled or off-phase opening is introduced by the change. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Watch
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false


open Two.Feedback
variable {x y : Row} {d b : Bool} {q r : State} {p : Loop} {t : Nat}

def Input (x y : Row) (q : State) (b : Bool) :=
  (pad (literal b)).device.Live (exposed x) (supply 464 y) (label q)

theorem written (l : Down x ((pad (literal d)).make y)) (m : Mode x q) (b : Bool) :
    Input (Word.write x b) y q b := by
  have u := Loop.released (p:=pad (literal d)) l m
  have e := literal_pin (d:=d) l m
  by_cases h : b=d
  · subst b
    have z : Word.write x d=run x 533 := by
      funext j
      rw [Word.write]
      split
      · subst j;exact e.symm
      rfl
    rw [z,Input,←atPort]
    exact u
  have z : Word.write x b=changed x := by
    funext j
    rw [Word.write,changed,Recurrent.toggle]
    split
    · subst j;rw [e];cases d <;> cases b <;> simp_all
    rfl
  rw [z,show b=(!d) by cases d <;> cases b <;> simp_all]
  have a : ((Five.Device.ask d).seq ((Five.Device.key 1).seq idle)).Live
      (port x 41) (supply 464 y) (label q) := u
  have w := a.front.2
  rw [altered] at w
  exact w

theorem Input.finish (h : Input x y q b) :
    Down (run x 6033) y ∧ Mode (run x 6033) ((literal b).next q) := by
  have w := Loop.finish (p:=pad (literal b)) (q:=q) (y:=y) h
  rw [pad_next,show (pad (literal b)).period=6566 by rfl] at w
  exact w

theorem Input.aperture (h : Input x y q b) :
    Impact 464 (Five.Guarded.after x 585 1049) y ((pad (literal b)).next q) := by
  let v := pad (literal b)
  have a := v.device.run h
  have c : v.device.cost=10 := rfl
  unfold Five.Device.cost at c
  rw [c,Three.Cards.recurrent_after] at a
  have m : exposed x=Five.Guarded.after x 0 248 := by
    funext i
    simp [exposed,Five.Guarded.after,shift,frame,run,Int.sub_eq_add_neg]
  rw [m,Five.Guarded.after_after] at a
  have u := opening (q:=v.next q) (d:=464) (y:=y)
    (x:=Five.Guarded.after x (0+13*10) (248+19*10)) (by rw [Loop.next,encode_decode];exact a)
  rw [Five.Guarded.after_after] at u
  exact u

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Watch
