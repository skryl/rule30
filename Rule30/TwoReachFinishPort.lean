import Rule30.TwoReachFinishTest
import Rule30.TwoFiveVelocityRun

/-!
Send the terminal result to an arbitrary ready five-state tape,
or extract a guarded bit in two ticks. A following list of guarded
arithmetic tiles can then drive a Compass velocity decision.
-/
namespace Rule30.Two.Reach.High.Finish
open Rule30.Two.Feedback.Five (State Device Held packet)
open Rule30.Two.Feedback.Five
open Rule30.Two.Feedback.Control
open Ray (Label Table)
open Register (Reg encode)
open Routing.Op (LeftEq)
open Recurrent (frame toggle)

variable {m : Nat} {x y : Row}

def slot (d : Device) (s : State) (y : Row) : Row := fun i =>
  if i<0 then Dense.load d.tape y i else if i<8 then (packet s).testBit i.toNat else false

theorem loaded (d : Device) (s : State) (y : Row) : d.Live (slot d s y) y s := by
  refine ⟨fun _ h => if_pos h,?_⟩
  intro i hi
  rw [slot,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

theorem arrive {t n : Nat} {p : Table m} {s : Ray.State m} {g : Label m → Bool}
    (h : (device t p s n g).Live x y (encode (code t s))) :
    (terminal t p s n g).Live (frame x (front t p s n).cost) y (encode (origin t p s n)) := by
  rw [device] at h
  have a := h.split.2
  rw [front,lead_action] at a
  exact a

theorem carry {t n : Nat} {p : Table m} {s : Ray.State m} {g : Label m → Bool}
    (h : (device t p s n g).Live x y (encode (code t s))) :
    Held (frame x (device t p s n g).cost) y (OutPort.encode (yes p s n g)) := by
  have a := (device t p s n g).run h
  rw [action] at a
  exact a

theorem edited {d : Device} {r : Reg} (a : d.Live x y (encode r))
    (h : r.val.testBit 1=true) :
    d.Live (toggle x 7) y (encode (Register.swap r)) := by
  have b : packet (encode r) ^^^ (1 <<< 7)=packet (encode (Register.swap r)) := by
    have w : ∀ k : Reg, k.val.testBit 1=true →
        packet (encode k) ^^^ (1 <<< 7)=packet (encode (Register.swap k)) := by
      decide +kernel
    exact w r h
  refine ⟨fun i hi => (if_neg (by omega : i≠7)).trans (a.base _ hi),?_⟩
  have c := Recurrent.changed a.data 7
  rw [b,show (0:Int)+↑(7:Nat)=7 by rfl] at c
  exact c

def send (x : Row) (d : Device) := Ruler.frame (frame x d.cost) 2

theorem position (x : Row) (d : Device) (j : Int) :
    send x d j=run x (13*d.cost+2) (j+2-6*d.cost) := by
  unfold send Ruler.frame frame
  rw [Recurrent.translate,←run_add];rfl

def Emits (x y : Row) (q : Bool) := LeftEq x y ∧ x 0=q ∧ x 1=true

theorem ready {d : Device} {r : Reg} {b : Bool}
    (h : d.Live x (OutPort.shield y) (encode r))
    (a : d.action (encode r)=OutPort.encode b) : Emits (send x d) y b := by
  have u := d.run h
  rw [a] at u
  exact OutPort.send u

def input (t : Nat) (p : Table m) (s : Ray.State m) (n : Nat) (g : Label m → Bool) (y : Row) :=
  slot (device t p s n g) (encode (code t s)) (OutPort.shield y)

theorem launch (t : Nat) (p : Table m) (s : Ray.State m) (n : Nat) (g : Label m → Bool) (y : Row) :
    Emits (send (input t p s n g y) (device t p s n g)) y (yes p s n g) :=
  ready (loaded _ _ _) (action _ _ _ _ _)

theorem counterfactual (t : Nat) (p : Table m) (s : Ray.State m) (n : Nat)
    (g : Label m → Bool) (y : Row) (h : (origin t p s n).val.testBit 1=true) :
    let z := frame (input t p s n g y) (front t p s n).cost
    Emits (send (toggle z 7) (terminal t p s n g)) y
      (output t p s n g (Register.swap (origin t p s n))) :=
  ready (edited (arrive (loaded _ _ _)) h) (finish _ _ _ _ _ _)

theorem arithmetic (ds : List Guarded.Tile) {q : Bool}
    (e : Emits x (Guarded.compile ds y) q) :
    let z := Velocity.out x ds
    Guarded.Valid x ds ∧ Emits z y (Guarded.compute ds q) := by
  have a := Guarded.go ds e.1 e.2.2
  rw [e.2.1] at a
  exact a

open Rotor.Front.Pair.Compass (Record)

theorem motion (ds : List Guarded.Tile) {q : Bool}
    (e : Emits x (Guarded.compile ds Velocity.arm) q) {j : Nat} (h : 0<j) :
    let b := Guarded.compute ds q
    Guarded.Valid x ds ∧ Record (Velocity.magnitude b j) (Velocity.station x ds j) ∧
      run x (Velocity.time ds j) (3+Velocity.time ds j-Velocity.width ds j)=(!b) := by
  obtain ⟨v,l,a,g⟩ := arithmetic ds e
  have u := Velocity.read (Velocity.lanes l g) h
  rw [a,Velocity.align] at u
  refine ⟨v,u,?_⟩
  have f := u.zero
  rw [Velocity.atSite] at f
  rw [f]
  cases Guarded.compute ds q <;> simp [Velocity.magnitude,show j≠0 by omega]

end Rule30.Two.Reach.High.Finish
