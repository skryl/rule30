import Rule30.DoubleTapeQuadFlashEnd
import Rule30.DoubleTapeQuadSensitive

/-!
Every output label of an unmodified 80-turn device is visible
1612 ticks after launch. This includes both initial and edited
arithmetic commands, with the same detector and no extra delay.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Flash
open Ruler Routing.Op Two.Feedback Arithmetic
open Five.Guarded (after after_after)
open Three.Loop (rim rim_cost rim_back)
open Five.Triple (Stage)
set_option Elab.async false

variable {x y : Row} {q : State} {p : Loop} {s : Five.State} {t : Nat}
  {low : Bool} {u : Arithmetic.Byte} {v w : List Bool} {b : Bool}

theorem released (h : Five.Held (Five.Guarded.after x t (t+572)) (p.tail y) s) (d : p.drift=675) :
    Seen (run x (t+377)) (p.decode s) := by
  have a := p.route.run h
  change Five.Held (Recurrent.frame (Five.Guarded.after x t (t+572)) p.route.cost)
    (supply p.drift y) (p.route.action s) at a
  rw [Loop.route,Five.Device.cost_map,Five.Device.apply_map,d] at a
  have e := opening (q:=p.decode s) a
  rw [Three.Cards.recurrent_after,after_after,after_after] at e
  exact seen e

theorem emitted (a : Down x (p.make y)) (h : Mode x q) (c : p.device.cost=80) :
    Seen (run x 1612) (p.next q) := by
  have g := p.device.run (Loop.released (p:=p) a h)
  rw [at195,Three.Cards.recurrent_after,after_after] at g
  change p.device.tape.length=80 at c
  rw [c] at g
  exact released (p:=p) (t:=1235) g (by rw [Loop.drift,Five.Device.cost,c])

theorem edited (a : Down x ((u.loop (Alter.kind low)).make y))
    (m : Mode x (Alter.need low))
    (e : Five.PairLatch.value u.bits=Five.Triple.Edit.expected (Alter.stage low))
    (eq : u.bits=v++b::w) (i : Stage) :
    let t := Alter.date low v.length i
    let z := run (Alter.changed x low v.length i) (1612-t)
    Seen z 0 ∨ Seen z 3 := by
  have lt : v.length<8 := by
    have h := u.width
    rw [eq,List.length_append,List.length_cons] at h
    omega
  obtain ⟨s,h,c⟩ := Five.Triple.Edit.edited
    (Alter.loaded (u:=u) (low:=low) a m) e eq i
  have f : Five.Triple.final (Alter.stage low) 8=2 :=
    (by decide : ∀ z : Bool,Five.Triple.final (Alter.stage z) 8=2) _
  rw [u.width,f] at c
  rw [u.width,Alter.moved x low _ i lt] at h
  let k := Arithmetic.Byte.pad (Alter.kind low)
  let L := u.loop (Alter.kind low)
  have z := (rim k).run h
  have g : (rim k).tape.length=k := rim_cost _
  have d : L.drift=675 := by
    change 195+6*(u.device (Alter.kind low)).cost=_
    rw [Arithmetic.Byte.cost]
  have y : L.decode ((rim k).action s)=Five.Triple.Four.returned s := by
    change Five.Triple.Four.returned (Three.Loop.back k ((rim k).action s))=_
    rw [rim_back]
  have bounds := Alter.bounds low v.length i lt
  have tm : Alter.ticks low+13*k=1235 ∧ Alter.cells low+19*k=1807 := Alter.timing low
  rw [Three.Cards.recurrent_after,g,after_after,
    show Alter.ticks low-Alter.date low v.length i+13*k=1235-Alter.date low v.length i by omega,
    show Alter.cells low-Alter.date low v.length i+19*k=1235-Alter.date low v.length i+572 by omega] at z
  have obs := released (p:=L) z d
  rw [y,show 1235-Alter.date low v.length i+377=1612-Alter.date low v.length i by omega] at obs
  rcases Alter.select s c with r|r
  · rw [r] at obs;exact Or.inl obs
  rw [r] at obs;exact Or.inr obs

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Flash
