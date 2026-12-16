import Rule30.TrackChimePulseObserver
import Rule30.TrackChimePulseCause

/-! Correctness for every input of the fixed eight-phase interpreter.
The verdict still uses an external observer on two columns per command. -/
namespace Rule30.TrackChime.Pulse.Pair
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track hiding frame
open DoubleRelay.Bobbin
open Cycle (Board)
open Beat (Routed)
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {P w : Word} {H : Prop} {n : Nat}

theorem records (readout : Nat → Bool) (date : Nat → Nat)
    (read : ∀i,readout i=TrackTriplet.samples P w i)
    (ordered : ∀i j,i<j → date i<date j)
    (phase : ∀i,date i%35=TrackTriplet.arrival P w (adjust w) i%35) :
    ∃f,Routed (TrackTriplet.pulses P w (adjust w)) (fun t => ∃i,readout i=true ∧ date i=t) f := by
  classical
  let start := TrackTriplet.arrival P w (adjust w)
  let f := fun t => if r : ∃i,start i=t then date (Classical.choose r) else 0
  have unique (i j : Nat) (r : start i=start j) : i=j := by
    rcases Nat.lt_trichotomy i j with lt|eq|gt
    · have : start i<start j := TrackTriplet.growing _ _ _ lt
      omega
    · exact eq
    have : start j<start i := TrackTriplet.growing _ _ _ gt
    omega
  have act (i : Nat) : f (start i)=date i := by
    have r : ∃k,start k=start i := ⟨i,rfl⟩
    dsimp only [f]
    rw [dif_pos r,unique _ _ (Classical.choose_spec r)]
  refine ⟨f,?_,?_,?_⟩
  · rintro _ _ ⟨i,_,rfl⟩ ⟨j,_,rfl⟩ e
    rw [act i,act j]
    exact ordered _ _ (TrackTriplet.reflects e)
  · rintro _ ⟨i,_,rfl⟩
    rw [act i,phase i]
  intro t
  constructor
  · rintro ⟨i,v,rfl⟩
    rw [read i] at v
    exact ⟨_,⟨i,v,rfl⟩,act i⟩
  rintro ⟨_,⟨i,v,rfl⟩,rfl⟩
  exact ⟨i,by rw [read i];exact v,(act i).symm⟩

theorem detect (a : Board P w) (m : Nat)
    (h : Latch.Emitter P w H) (g : Octet.Armed a.x) (l : wide a m) (e : a.R=73400320) :
    TrackChime.Trio.locked (trace P w a.x m) ↔ H := by
  have v (i j : Nat) (u : i<j) : report P w a.x m i<report P w a.x m j := by
    have := next m a h g l e u
    exact Nat.lt_of_lt_of_le this (Nat.le_add_right _ _)
  obtain ⟨_,r⟩ := records _ _ (readPair m a h g l e) v (aligned m a h g l e)
  unfold trace
  rw [TrackChime.Trio.transport r,TrackTriplet.raw]
  exact TrackTriplet.alignedLock h (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)))

theorem script (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) :
    TrackChime.Trio.locked
      (trace Latch.Script.P (Latch.Script.word q s)
        (Octet.board Latch.Script.P (Latch.Script.word q s)).x 12500000) ↔
      Halts (Two.step q) (Two.stopped q) s := by
  apply detect _ _ (Latch.Script.correct q s) (Octet.liveBoard _ _)
  · change 38+147849216≤12*12500000
    decide
  rfl

end Rule30.TrackChime.Pulse.Pair
