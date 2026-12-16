import Rule30.DoubleRelayBobbinTrackSevenWheelTriple
import Rule30.DoubleRelayBobbinTrackSevenSupply
import Rule30.TrackChimeCourierDelay

/-! Uniform clock conversion for the prepared and literal installations.
Whole-round delay can be chosen separately for each pulse, e.g. at
Courier speed from a monotonically advancing sequence of stations. -/
namespace Rule30.TrackChime.Seven.Wheel
open TagRelay TagRelay.Apex
open ForwardLoom.B75.Diagonal (data enable agrees)
open Trio (State)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 1500000

open DoubleRelay.Bobbin.Track.Latch
open HiddenTile.Ivy.Fifo (Word)

variable {P v : Word} {lit : Bool} {x : Row} {H : Prop} {p : Nat → Prop}
variable {f g : Nat → Nat}

def wait (lit : Bool) := if lit then 2097151 else 0

def transmit (lit : Bool) (f : Nat → Nat) (t : Nat) := wait lit + t + round*f t

def Slots (p : Nat → Prop) (lit : Bool) :=
  ∀t,p t → t%1048576=(if lit then 1 else 0)

/-- Backlogs can shrink as long as the next high still lands later. -/
theorem link (h : Slots p lit)
    (l : ∀a b,p a → p b → a<b → transmit lit f a<transmit lit f b) :
    Link p (transmit lit f) := by
  refine ⟨fun ha hb e => l _ _ ha hb e,?_,?_⟩
  · intro t _
    unfold transmit wait round
    split <;> omega
  intro t e
  have r := h t e
  unfold transmit wait round
  cases lit <;> simp only [Bool.false_eq_true,↓reduceIte] at r ⊢ <;> omega

theorem relay (h : Slots p lit) (l : ∀a b,p a → p b → a<b → f a≤f b) :
    Link p (transmit lit f) := by
  apply link h
  intro a b e v r
  have := l a b e v r
  unfold transmit round
  omega

def courier (lit : Bool) (g : Nat → Nat) (t : Nat) :=
  wait lit + t + Courier.period 391 * g t

theorem slow : Courier.period 391=10*round := rfl

theorem through (h : Slots p lit) (l : ∀a b,p a → p b → a<b → g a≤g b) :
    Link p (courier lit g) := by
  have z : courier lit g=transmit lit (fun t => 10*g t) := by
    funext t
    unfold courier transmit round Courier.period
    dsimp only
    omega
  rw [z]
  exact relay h (fun a b e v r => Nat.mul_le_mul_left 10 (l a b e v r))

theorem available (t : Bell.Tuned P) (h : Emitter P v H) (lit : Bool) :
    Slots (Span.pulses P v lit 0) lit := by
  rintro _ ⟨i,_,rfl⟩
  obtain ⟨n,z⟩ := Seven.grid t h lit 0 i
  unfold Seven.date Span.arrival Seven.delay at *
  cases lit <;> simp only [Bool.false_eq_true,↓reduceIte,Nat.mul_zero,Nat.add_zero] at * <;> omega

theorem conditional (t : Bell.Tuned P) (h : Emitter P v H)
    (z : Link (Span.pulses P v lit 0) f) (a : Armed triple x)
    (e : Supplies x (sent (Span.pulses P v lit 0) f)) (dense : Bool) :
    ((∃j,test count dense x j) ↔ H) ∧
    ((∃j,∀m,j≤m → test count dense x (1048576*m+15679)) ↔ H) := by
  have b := three a z e dense
  rw [Span.lock_iff t h lit (by decide)] at b
  exact b

variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

def source (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) (lit : Bool) :=
  Span.pulses Script.P (Script.word q s) lit 0

theorem script (a : Armed triple x)
    (l : ∀i j,source q s lit i → source q s lit j → i<j → g i≤g j)
    (e : Supplies x (sent (source q s lit) (courier lit g))) (dense : Bool) :
    (∃j,test count dense x j) ↔ Halts (Two.step q) (Two.stopped q) s :=
  (conditional Bell.tuned (Script.correct q s)
    (through (available Bell.tuned (Script.correct q s) lit) l) a e dense).1

theorem fixed (a : Armed triple x)
    (e : Supplies x (Span.pulses Script.P (Script.word q s) lit (wait lit))) (dense : Bool) :
    (∃j,test count dense x j) ↔ Halts (Two.step q) (Two.stopped q) s := by
  apply script q s (lit:=lit) (g:=fun _ => 0) a (fun _ _ _ _ _ => Nat.le_refl _) _ dense
  have z : sent (source q s lit) (courier lit (fun _ => 0))=
      Span.pulses Script.P (Script.word q s) lit (wait lit) := by
    funext t
    apply propext
    constructor
    · rintro ⟨_,⟨i,v,rfl⟩,rfl⟩
      exact ⟨i,v,by simp [Span.arrival,courier]⟩
    rintro ⟨i,v,rfl⟩
    exact ⟨_,⟨i,v,rfl⟩,by simp [Span.arrival,courier]⟩
  rwa [z]

end Rule30.TrackChime.Seven.Wheel
