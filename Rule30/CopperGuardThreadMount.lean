import Rule30.CopperGuardThreadMovie
import Rule30.CopperGuardThreadTune
/-!
One layout per size, with the alternatives and the identifying
bit supplied only through the ordinary source word. The date
comes from a virtual baseline, shared across all pairs.
-/
namespace Rule30.Copper.GuardThread
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)

open GuardBatch (zeros rep copies plainJoin)
open Siren (plain packet Tape)

open Queue.Binary (State Move parse)

def clock (s : Nat) := (GuardFork.Socket.mk program (rank s) 0 0).clock
def stopAge (s : Nat) := age (rank s) (train s)
def rig (s : Nat) : Rail :=
  ⟨program,rank s,tune (clock s) s (s+1),stopAge s-base s,
    (tuned (clock s) s (s+1) (Nat.le_refl _)).1⟩
def board (s j : Nat) (b : Bool) := (rig s).sender (input s j b)
def row (s j : Nat) (b : Bool) := (rig s).row (input s j b)
def stamp (s j : Nat) (b : Bool) := (rig s).stamp (input s j b)
def tick (s j : Nat) (b : Bool) := (rig s).tick (input s j b)
def T (s : Nat) := (rig s).socket.tick

theorem freeClock (p : CTS.Program) (k u : Nat) :
    (GuardFork.Socket.mk p k u 0).clock=(GuardFork.Socket.mk p k 0 0).clock := rfl

theorem idle (s : Nat) : (rig s).clock=clock s :=
  freeClock program (rank s) ((rig s).p*(rig s).D)

variable (s j : Nat)

theorem fixedPeriod : (rig s).socket.period=2^40 := by
  have a : (5:Nat)≤Nat.log2 34 := (Nat.le_log2 (by decide)).mpr (by decide)
  have b : Nat.log2 34<6 := (Nat.log2_lt (by decide)).mpr (by decide)
  have g : (rig s).socket.halves=34 := by
    change ((Queue.Fast.raw program).length+1)/2=34
    decide
  rw [GuardFork.Socket.period,GuardFork.Socket.power,g,show Nat.log2 34=5 by omega]

variable (h : j≤s) (b : Bool)
include h

theorem calibrated :
    phase (rig s).clock s j b (rig s).p=(!b) := by
  have projection (v : CTS.Program) (k p d : Nat) (e : p%4=1) :
      (Rail.mk v k p d e).p=p := rfl
  rw [idle,rig,projection]
  exact (tuned (clock s) s (s+1) (Nat.le_refl _)).2 j (by omega) h b

theorem small : age 0 (input s j b)<2^rank s := by
  have a : span s j<meet s := by
    have := timing s j h;omega
  have g := (shape s j b).2
  have v := (Queue.Binary.bounds (input s j b)).2
  have e := Nat.pow_le_pow_right (by decide : 0<2)
    (show (input s j b).length+1+2≤rank s by unfold rank;omega)
  rw [Nat.pow_add _ _ 2,show 2^2=4 by decide] at e
  simp only [age,Nat.pow_zero,Nat.one_mul]
  omega

theorem window : 0<delta s j b ∧ delta s j b<2^rank s := by
  obtain ⟨e,z,m⟩ := ages s j h b
  have f := small s j h b
  exact ⟨by rw [m];exact Nat.mul_pos (Nat.two_pow_pos _) (by omega),by omega⟩

theorem ageShift : age 0 (input s j b)+(rig s).D=delta s j b+stopAge s := by
  have g := (ages s j h b).1
  have f := small s j h b
  have a : 2^rank s≤stopAge s := Nat.le_mul_of_pos_right _ (by omega)
  change _+(stopAge s-base s)=_
  omega

theorem advance (i : Nat) :
    let c := board s j b
    let t := stamp s j b i
    let z := current s j b i
    State c z t ∧ parse c (rig s).socket.width (c.row t) i z.tape=true ∧
      ∃ k, 0<k ∧ (∀ d, Move c (Queue.Fast.shape program) (c.row t) d ↔ d=k) ∧
        t+k=stamp s j b (i+1) ∧ State c (CTS.next z) (t+k) :=
  (rig s).advance _ i (livePair s j h b (i+1))

theorem earlier {i k : Nat} (l : i<k) : tick s j b i<tick s j b k :=
  (rig s).earlier _ (livePair s j h b k) l

theorem absolute (i : Nat) :
    age 0 (input s j b)+stamp s j b i=age i (current s j b i).tape :=
  (rig s).absolute _ i (livePair s j h b i)

theorem latch : run ((rig s).seed (input s j b)) (T s) ((rig s).socket.port+31)=b := by
  rw [T,(rig s).latch,ageShift _ _ h,Nat.mul_add,←Nat.add_assoc]
  let v := true::true::false::Siren.render (buffer (s+1))
  have g : stopAge s=age (rank s) (false::v) := rfl
  obtain ⟨z,u,q⟩ := GuardBatch.factor (rank s) (rig s).p (rig s).legal false v
  change (rig s).clock.row (GuardBatch.bias (rig s).clock (rank s)+
    (rig s).p*delta s j b+(rig s).p*stopAge s) ((rig s).clock.tap (rank s+1))=_
  rw [g,u,←Nat.add_assoc,(rig s).clock.stride,←GuardBatch.read,q]
  have p := calibrated s j h b
  unfold phase at p
  rw [p]
  cases b <;> decide

end Rule30.Copper.GuardThread
