import Rule30.TwoFiveWrittenTest

/-! An intervention on the raw high bit of the completed write
changes the guard's data input without disturbing the next tape. -/
namespace Rule30.Two.Feedback.Five.Written
open Rotor.Front (shift)
open Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade (Digit)
open Routing.Op (LeftEq)
open Packet Plan.Packed
open Ruler (frame)
open Recurrent (toggle)

def edit (x : Row) (e : Bool) := if e then toggle x 3 else x

variable {x y : Row} {u : Cmd}

private theorem edited (d : Digit) (q : Bool) (z : Fin 4) (clear : (raw d q).testBit 0=false) :
    agree 2 (evolve (join 1 18 (join 1 11 sensor.bits (raw d q ^^^ (1 <<< 3))) z.val) 9)
      (2+(!(raw d q).testBit 3).toNat)=true := by
  decide +revert +kernel

private theorem inverted (h : Known x 0) (a : sensor.Present (toggle x 3)) (l : x 0=false) :
    Guarded.after (toggle x 3) 9 11 0=(!x 3) ∧ Guarded.after (toggle x 3) 9 11 1=true := by
  obtain ⟨d,q,b⟩ := h
  have c : (raw d q).testBit 0=false := (b 0 (by decide)).trans l
  have k := Recurrent.changed b 3
  let r := Center.Reverse.word (toggle x 3) 7 2
  have hr : r<4 := Center.Reverse.short ..
  have v : Has (toggle x 3) 7 2 r := fun _ hi => Center.word_bit _ _ hi
  have z := ((Has.append a k).append v).after (m:=2) 9 (by decide)
  have f := z.replace (Nat.le_refl _) (edited d q ⟨r,hr⟩ c)
  have bits (v : Bool) : (2+v.toNat).testBit 0=v ∧ (2+v.toNat).testBit 1=true :=
    by decide +revert +kernel
  obtain ⟨p,g⟩ := bits (!(raw d q).testBit 3)
  exact ⟨(f 0 (by decide)).symm.trans (p.trans (congrArg Bool.not (b 3 (by decide)))),
    (f 1 (by decide)).symm.trans g⟩

theorem intervene (h : Known x 0) (l : x 0=false) (p : LeftEq x (sensor.load y)) (e : Bool) :
    let z := Guarded.after (edit x e) 9 11
    LeftEq z y ∧ z 0=(x 3 ^^ e) ∧ z 1=true := by
  have a : LeftEq (edit x e) (sensor.load y) := by
    intro j hj
    cases e <;> simp [edit,toggle,show j≠3 by omega,p j hj]
  obtain ⟨m,k⟩ := Routing.Op.readied safe a
  refine ⟨?_,?_⟩
  · intro i hi
    rw [Guarded.after,shift,frame,
      show i+ -↑(11:Nat)+↑(9:Nat)=i+↑(9:Nat)-↑(11:Nat) by omega]
    exact k i hi
  cases e with
  | false => simpa [edit] using sense h m
  | true => simpa [edit] using inverted h m l

def Cmd.issue (u : Cmd) (x : Row) (e : Bool) := Guarded.after (edit (u.returned x) e) 9 11

theorem Cmd.deliver (h : LeftEq x (u.gate.make y)) (g : x 1=true) (e : Bool) :
    u.Trace x ∧ LeftEq (u.issue x e) y ∧
      u.issue x e 0=(decide (u.cut<u.value x) ^^ e) ∧ u.issue x e 1=true := by
  have v := Cmd.trace (send (d:=u.debit) (y:=y) h g u.pos).1
  have k := u.debit.tile.send (y:=sensor.load y) h g
  have r := intervene v.arithmetic.packet v.borrow k.2.1 e
  dsimp only at r
  change LeftEq (u.issue x e) y ∧ u.issue x e 0=(u.returned x 3 ^^ e) ∧
    u.issue x e 1=true at r
  rw [v.sensor] at r
  exact ⟨v,r⟩

end Rule30.Two.Feedback.Five.Written
