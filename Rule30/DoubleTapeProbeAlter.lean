import Rule30.DoubleTapeProbeSensor

/-! The detector and the next arithmetic opening see the same
intervention. Flip only the low written bit at the selected
16-tick crossing. The one-tick zero wire tests the old digit for
one instead of zero, with the rest of the receiver unaltered. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Sensor
open Ruler Two.Feedback
open Five (Device)
set_option Elab.async false

def changed (x : Row) (m : Nat) := flip (frame x (tick m)) (-7)
def physicalEdit (x : Row) (m : Nat) (p : Device) :=
  Five.FromRay.physicalEdit x (-9) (test m) p (tick m) (-7)
def address (m : Nat) (p : Device) : Int := -7+↑(tick m)+site m p
def opposite (d : Digit) (m n : Nat) := decide ((lowOut d m n).val=1)

variable {x : Row} {d : Digit} {m n : Nat} {p : Device}

theorem physicalEdit.single (x : Row) (m : Nat) (p : Device) (j : Int) :
    physicalEdit x m p j≠run (place x m p) (tick m) j ↔ j=address m p :=
  Recurrent.toggle_one ..

theorem physicalEdit.after (x : Row) (m : Nat) (p : Device) (u : Nat) (j : Int) :
    run (physicalEdit x m p) u (j+↑(tick m+u:Nat)+site m p)=frame (changed x m) u j :=
  Five.FromRay.physical_after ..

theorem flipWire (z : Row) (g : z (-9)=true) :
    wire (flip z (-7))=decide (value z=1) := by
  rw [wire.zero,control,value,value]
  simp only [flip,if_neg (by decide : (-9:Int)≠ -7),if_neg (by decide : (-8:Int)≠ -7),
    if_pos rfl,g]
  cases z (-7) <;> cases z (-8) <;> decide

theorem Loaded.guard (h : Loaded x d m n p) (le : m≤n) :
    frame x (tick m) (-9)=true := by
  obtain ⟨_,_,t,_⟩ := h.ready.advance le
  rw [tick,Ruler.add]
  exact t.early.2

theorem Loaded.invert (h : Loaded x d m n p) (le : m≤n) :
    wire (changed x m)=opposite d m n := by
  rw [changed,flipWire _ (h.guard le),(h.signal le).1]
  rfl

theorem Loaded.edited (h : Loaded x d m n p) (le : m≤n) (u : Nat) :
    Five.detector.fires (run (physicalEdit x m p) u) ↔
      tick m+u=date m p ∧ p.action (Five.Receiver.result (opposite d m n))=0 := by
  have a := (h.good le).intervene (p:= -7) (u:=tick m)
    (by unfold test tick;omega) (by unfold test tick;omega) u
  rw [show test m-tick m=1 by unfold test tick;omega] at a
  rw [←h.invert le]
  exact a

theorem Loaded.reenter (h : Loaded x d m n p) (le : m<n) :
    let z := frame x (tick m)
    let y := changed x m
    Ready (frame y 64624) false (digit y) (z (-10) ^^ opposite d m n) (n-(m+1)) := by
  obtain ⟨_,_,t,_⟩ := h.ready.advance (Nat.le_of_lt le)
  rw [show n-m=n-(m+1)+1 by omega] at t
  have a := t.lowFlip.1
  rw [←Ruler.add,show duration m+16=tick m by rfl] at a
  change Ready (frame (changed x m) 64624) false (digit (changed x m))
    (update (changed x m)) _ at a
  rw [update,h.invert (Nat.le_of_lt le),
    show changed x m (-10)=frame x (tick m) (-10) by rw [changed,flip,if_neg (by decide)]] at a
  exact a

theorem Loaded.causal (h : Loaded x d m n p) (le : m<n) :
    let t := duration (m+1)
    let j := -10+↑t+site m p
    run (physicalEdit x m p) 64624 j≠run (place x m p) t j ↔
      (lowOut d m n).val<2 := by
  have q : frame (changed x m) 64624 (-10)≠frame x (duration (m+1)) (-10) ↔
      (lowOut d m n).val<2 := by
    rw [(h.reenter le).high,(h.retained le).high]
    exact (show ∀ b : Bool, ∀ v : Digit,
      (b ^^ decide (v.val=1))≠(b ^^ decide (v.val=0)) ↔ v.val<2 by decide) _ _
  have e := physicalEdit.after x m p 64624 (-10)
  rw [show tick m+64624=duration (m+1) by unfold tick duration;omega] at e
  dsimp only
  rw [e,physical]
  exact q

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Sensor
