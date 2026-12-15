import Rule30.TwoFiveMuxMount
import Rule30.DoubleTapeSocketEpoch

/-!
A finite stationary five-state computation shares a literal selector
with a recurring arithmetic train. Switching that one site advances
the phase of the modular up-counter by half a period and reverses the
initial mux decision. The independent countdown, zero pulse and
signed operand operation repeat unchanged.
-/
namespace Rule30.Two.Feedback.Five.Mux
open Rotor.Front.Pair.Compass.DoubleTape.Receiver
open Ruler (frame)

variable {p u v : Bool} {r : Nat → Int}

def wiresIn (p u v : Bool) (r : Nat → Int) (k n b : Nat) :=
  upper (Socket.board p u v r k n b) (Socket.anchor r k)

def machine (p u v : Bool) (r : Nat → Int) (k n b s : Nat) (d : Device) :=
  board s d (wiresIn p u v r k n b)

def active (p u v : Bool) (r : Nat → Int) (k n b s : Nat) (d : Device) (m : Nat) :=
  let z := align s d (Socket.anchor r k) (machine p u v r k n b s d)
  Socket.Command (frame z (Socket.epoch r k n*m)) p u v r k n b

theorem repeat_high (g : Socket.Generator p u v r) (k n b m : Nat) :
    ∀ i≥r k, frame (Socket.board p u v r k n b) (Socket.epoch r k n*m) i=
      Socket.board p u v r k n b i := by
  have h := (g.reset (k:=k) (n:=n) (b:=b) (y:=Socket.board p u v r k n b)
    (fun _ _ => rfl)).1
  intro i hi
  have e := h.repeatAt m 0 i (by unfold Socket.anchor;omega)
  rwa [Nat.add_zero,Ruler.origin] at e

theorem periodic (g : Socket.Generator p u v r) (k n b s : Nat) (d : Device) (m : Nat) :
    active p u v r k n b s d m := by
  apply g.commandOf
  intro i hi
  exact (rays s d _ (Socket.anchor r k) _ i (by unfold Socket.anchor;omega)).trans
    (repeat_high g k n b m i hi)

theorem select (g : Socket.Generator p u v r) (k n b : Nat) :
    output (wiresIn p u v r k n b) 0=
      (Socket.board p u v r k n b (r k) ^^ Socket.board p u v r k n b (r k+1)) :=
  (recorded (g.core k n b) 0).trans (g.read k n b)

/-- Same position, same compiled left tape and timing for both
    arithmetic phases. The only change is the raw selector bit. -/
theorem switch (g : Socket.Generator p u v r) (k n b s : Nat) (d : Device) :
    machine p u v r k n (b+2^k) s d=
      Recurrent.toggle (machine p u v r k n b s d) (port s d+1) := by
  obtain ⟨e,f,_⟩ := g.switch k n b
  have w := single (a:=Socket.anchor r k) e f (by unfold Socket.anchor;omega) s d
  rw [show r k+distance s d (Socket.anchor r k)=port s d+1 by
    unfold distance Socket.anchor;omega] at w
  exact w

theorem opposite (g : Socket.Generator p u v r) (k n b : Nat) :
    output (wiresIn p u v r k n (b+2^k)) 0=(!output (wiresIn p u v r k n b) 0) := by
  unfold wiresIn
  rw [recorded (g.core k n _),recorded (g.core k n _)]
  exact (g.switch k n b).2.2

theorem pair_orbits (g : Socket.Generator p u v r) (k n b : Nat) :
    let x := machine p u v r k n b 0 Device.skip
    let y := machine p u v r k n (b+2^k) 0 Device.skip
    let t := Receiver.date 6 Device.skip
    y=Recurrent.toggle x (port 0 Device.skip+1) ∧
    (∀ i, detector.fires (run x i) ↔ i=t ∧ output (wiresIn p u v r k n b) 0=true) ∧
    (∀ i, detector.fires (run y i) ↔ i=t ∧ output (wiresIn p u v r k n b) 0=false) ∧
    ∀ m, active p u v r k n b 0 Device.skip m ∧ active p u v r k n (b+2^k) 0 Device.skip m := by
  refine ⟨switch g k n b 0 Device.skip,alarm 0 _ ,?_,fun m =>
    ⟨periodic g k n b 0 Device.skip m,periodic g k n (b+2^k) 0 Device.skip m⟩⟩
  intro i
  rw [machine,alarm,opposite g]
  exact and_congr Iff.rfl (by cases output (wiresIn p u v r k n b) 0 <;> decide)

/-- Altering a write does not alter any higher ray. At every
    subsequent epoch the very same arithmetic train restarts. -/
theorem retained (g : Socket.Generator p u v r) (k n b j : Nat) (d : Device) (m : Nat)
    (h : tick (wiresIn p u v r k n b) j≤Socket.epoch r k n*m) :
    let a := Socket.anchor r k
    let w := wiresIn p u v r k n b
    let t := tick w j
    let z := patch j d w
    let row := fun i => run z (Socket.epoch r k n*m-t) (i+distance (j+1) d a+↑(Socket.epoch r k n*m))
    Socket.Command row p u v r k n b := by
  apply g.commandOf
  intro i hi
  have e := preserved j d (Socket.board p u v r k n b) (Socket.anchor r k)
    (Socket.epoch r k n*m-tick (wiresIn p u v r k n b) j) i (by unfold Socket.anchor;omega)
  dsimp only at e
  rw [show tick (upper (Socket.board p u v r k n b) (Socket.anchor r k)) j+
      (Socket.epoch r k n*m-tick (wiresIn p u v r k n b) j)=Socket.epoch r k n*m by
      unfold wiresIn at *;omega] at e
  exact e.trans (repeat_high g k n b m i hi)

end Rule30.Two.Feedback.Five.Mux
