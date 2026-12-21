import Rule30.BobbinLogicTailPrimeRotorCap
import Rule30.BobbinLogicTailPrimeRotorBarrington

/-!
Many-one recognition of layered circuits by one fixed local event.
A positive literal stencil over the input assignment selects the
initial row. No timing parameter or extra cell enters the detector.
The checkerboard at the west and blank at the east are fixed.
-/
namespace Rule30.Complexity.Positive.Acceptance
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Pulse.Five (Formula)
open Rotor.Cap (detector)
open HiddenTile.Restart (Past)

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

variable {α : Type}

def board (f : Formula α) (a : α → Bool) := Rotor.Cap.board (Receiver.code (.neg f) a)
def deadline (f : Formula α) := Rotor.Cap.stop (plan (.neg f)).length

def wire (f : Formula α) (p : Int) : Pin α :=
  if p < -↑(deadline f) then
    if HiddenTile.Restart.under Rotor.Cap.drive 0 (deadline f) Rotor.Cap.checker p then .o else .z
  else Receiver.wire (.neg f) (-10984+p)

theorem projects (f : Formula α) (a : α → Bool) (p : Int) :
    load a (wire f p)=board f a p := by
  rw [wire,board,Rotor.Cap.board,Receiver.length]
  unfold deadline
  split
  · cases HiddenTile.Restart.under Rotor.Cap.drive 0 (Rotor.Cap.stop (plan (.neg f)).length) Rotor.Cap.checker p <;> rfl
  exact Receiver.projects _ _ _

theorem result (f : Formula α) (a : α → Bool) :
    Rotor.Program.bit (Receiver.code (.neg f) a)= !(f.eval a) := answer (.neg f) a

/-- No deadline in the recognition condition. -/
theorem accepts (f : Formula α) (a : α → Bool) :
    detector.eventually (board f a) ↔ f.eval a=true := by
  rw [board,Rotor.Cap.eventually,result]
  cases f.eval a <;> simp

theorem silent (f : Formula α) (a : α → Bool) (h : f.eval a=false) (t : Nat) :
    ¬detector.fires (Rule30.run (board f a) t) :=
  Rotor.Cap.never ((result f a).trans (by rw [h];rfl)) t

theorem first (f : Formula α) (a : α → Bool) (h : f.eval a=true) :
    ∃t, t+48=deadline f ∧ detector.fires (Rule30.run (board f a) t) ∧
      ∀s<t, ¬detector.fires (Rule30.run (board f a) s) := by
  have p := Rotor.Cap.positive ((result f a).trans (by rw [h];rfl))
  rw [Receiver.length] at p
  exact ⟨_,p⟩

theorem polynomial (f : Formula α) (n c : Nat) (h : 2^Two.Barrington.rank f≤n^c) :
    deadline f≤350000*n^(2*c) ∧
    10984+Rotor.Program.anchor (plan (.neg f)).length≤500000*n^(2*c) := by
  obtain ⟨b,d⟩ := Receiver.polynomial (.neg f) n c h
  unfold Receiver.width Rotor.Program.size Rotor.Terminal.extent Rotor.Program.cap at b
  unfold Receiver.deadline Rotor.Program.last Rotor.Terminal.date Rotor.Program.cap at d
  unfold deadline Rotor.Cap.stop Rotor.Program.anchor Rotor.Terminal.origin
  omega

/-- The same positive stencil works for all assignments, with polynomial
width and time at logarithmic binary depth. The local event is tested
for occurrence anywhere in the infinite forward orbit. -/
theorem circuit {m : Nat} (x : Fin m → Balanced.Source α)
    (us : List (Balanced.Layer m)) (j : Fin m) (n c : Nat) (h : 2^us.length≤n^c) :
    ∃ (v : Int → Pin α) (d : Nat), d≤350000*n^(2*c) ∧ ∀a : α → Bool,
      let y : Row := fun z => load a (v z)
      Past y (-4*↑d) ∧
      (∀z : Int, ↑(500000*n^(2*c):Nat)<z → y z=false) ∧
      (detector.eventually y ↔ Balanced.compute x a us j=true) ∧
      (Balanced.compute x a us j=true → ∃t, t+48=d ∧ detector.fires (Rule30.run y t) ∧
        ∀s<t, ¬detector.fires (Rule30.run y s)) := by
  let f := Balanced.expand x us j
  have k : 2^Two.Barrington.rank f≤n^c :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (Balanced.expand_rank x us j)) h
  obtain ⟨d,b⟩ := polynomial f n c k
  refine ⟨wire f,deadline f,d,?_⟩
  intro a
  have e : (fun z => load a (wire f z))=board f a := funext (projects f a)
  have u : Balanced.compute x a us j=f.eval a := (Balanced.expand_correct _ _ _ _).symm
  dsimp only
  rw [e,u]
  refine ⟨?_,?_,accepts f a,first f a⟩
  · have t := Rotor.Cap.west (Receiver.code (.neg f) a)
    rw [Receiver.length] at t
    exact t
  intro z l
  rw [projects,board]
  apply Rotor.Cap.east
  rw [Receiver.length]
  omega

end Rule30.Complexity.Positive.Acceptance
