import Rule30.CopperPianoContact

/-! A genuine stationary contact for every fixed-interpreter terminal cycle, on a separate installation for each requested rank. The launch clock remains external. A first 01 by itself is not a halt criterion. -/
namespace Rule30.Copper.Piano
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch (initial seed table Emitter)
open GuardFork (Socket)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open CopperGuard.Two (hitAt)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

variable {P v : Word} {H : Prop} {k : Nat}

structure Delivered (P v : Word) (k : Nat) : Prop where
  reclaimed : returns P v k
  tick : time P v k (ordinal v k)=(rig P v k).tick
  sender : atSite (rig P v k) (tape v) (ordinal v k)=port (rig P v k)
  liveBit : reading (rig P v k) (tape v) (ordinal v k)=true
  first : Watched.Control.First (row P v k) (due (rig P v k))
  after : time P v k (ordinal v k)<due (rig P v k)
  next : closeAt (rig P v k) (time P v k (ordinal v k+1))
  vetoed : ∀t,¬Watched.alarm.fires (change (rig P v k) (tape v) t)

theorem deliver (e : Emitter P v H) (h : returns P v k) : Delivered P v k := by
  have a := ready P v k
  have g := running e k
  have t := directTime a (g _) (by
    change (iterateSource CTS.next (initial P v) (ordinal v k)).tape=Aria.singleton
    unfold returns at h
    rw [h];rfl)
  have p := direct _ _ t
  have y : reading (rig P v k) (tape v) (rig P v k).command=true := by
    rw [reading,p,t,translateBy,position]
    exact front a
  refine ⟨h,t,p,y,report a,?_,?_,veto a t⟩
  · change (rig P v k).time (tape v) (rig P v k).command<_
    rw [t,due]
    omega
  apply (around a _).mp
  apply (synchronized e k _).mpr
  unfold returns at h
  rw [Code.plus,h]
  exact ⟨rfl,successor_fixed P⟩

theorem recognized (e : Emitter P v H) (n : Nat) :
    (∃k,n≤k ∧ together P v k) ↔ H := by
  constructor
  · rintro ⟨_,_,h⟩
    exact sound e h
  intro a
  obtain ⟨k,l,b⟩ := late e a n
  exact ⟨k,l,sends e b⟩

theorem recur (e : Emitter P v H) (n : Nat) :
    (∃k,n≤k ∧ ∀i,Delivered P v (k+5*i)) ↔ H := by
  constructor
  · rintro ⟨k,_,h⟩
    exact sound e (sends e (h 0).reclaimed)
  intro a
  obtain ⟨k,l,b⟩ := late e a n
  exact ⟨k,l,fun i => deliver e (more b i)⟩

open Track.Latch
variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m)) (n : Nat)

theorem universal :
    (∃k,n≤k ∧ ∃i,recent ((code Fixed.P k).row (Fixed.tape p s))
      (time Fixed.P (Fixed.word p s) k i)) ↔ Halts (Two.step p) (Two.stopped p) s := by
  simp only [show Fixed.tape p s=tape (Fixed.word p s) from rfl,installed]
  exact recognized (Fixed.correct p s) n

theorem universalCycle :
    (∃k,n≤k ∧ ∀i,Delivered Fixed.P (Fixed.word p s) (k+5*i)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  recur (Fixed.correct p s) n

end Rule30.Copper.Piano
