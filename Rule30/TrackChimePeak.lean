import Rule30.TrackChime

namespace Rule30.TrackChime
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line config cursor)
open ForwardLoom.Spur
open ForwardLoom.Trio (raw tape)
open TrackClock
set_option Elab.async false

variable {P w : Word} {i j k l h d e : Nat}

open DoubleRelay.Bobbin.Track.Timing (mass warning)

set_option maxRecDepth 4096

theorem preceding (P : Word) (hP : 0<P.length) (p : Bool) (n : Nat)
    (hn : 2≤mass p n) :
    let c := Weave.start (machine P).compile (p,List.replicate n false)
    ∃i d,(d=10 ∨ d=12) ∧ High c i ∧ iterateSource CTS.next c (i+d)=Timing.warning P := by
  generalize h : mass p n=r at hn
  induction r using Nat.strongRecOn generalizing p n with
  | ind r ih =>
    by_cases a : r<4
    · cases p
      · have : n=1 := by simp [mass] at h;omega
        subst n
        exact ⟨0,10,.inl rfl,rfl,Timing.near P hP false 1 (by decide)⟩
      have : n=2 := by simp [mass] at h;omega
      subst n
      refine ⟨18,12,.inr rfl,?_,Timing.near P hP true 2 (by decide)⟩
      have u := Weave.middleAt (machine P).compile (true,[false,false])
      rw [show 8*(true,[false,false]).2.length=16 from rfl] at u
      change (iterateSource CTS.next (Weave.start (machine P).compile (true,[false,false])) 18).tape.head?=_
      rw [show (18:Nat)=16+2 from rfl,Code.plus,u]
      rfl
    obtain ⟨q,k,u,b,c⟩ := Timing.division P p n
    rw [h] at b c
    have v := Timing.zero_cost P p n hP
    obtain ⟨i,d,y,f,g⟩ := ih (mass q k) (by omega) q k rfl (by omega)
    let c0 := Weave.cost (machine P).compile (p,List.replicate n false)
    refine ⟨c0+i,d,y,?_,?_⟩
    · unfold High
      rw [Code.plus,Weave.step,Weave.Machine.exactly,u]
      exact f
    rw [Nat.add_assoc,Code.plus,Weave.step,Weave.Machine.exactly,u]
    exact g

theorem warningFour (hP : 0<P.length) (a : Drain P w) :
    ∃i d,(d=10 ∨ d=12) ∧ High (boundary P w) i ∧
      iterateSource CTS.next (boundary P w) (i+d)=Timing.warning P := by
  obtain ⟨t,n,hn,r⟩ := a
  obtain ⟨i,d,y,f,g⟩ := preceding P hP false n (by simp [mass];omega)
  refine ⟨t+i,d,y,?_,?_⟩
  · unfold High
    rw [Code.plus,r]
    exact f
  rw [Nat.add_assoc,Code.plus,r]
  exact g

theorem phaseTwo (a : iterateSource CTS.next (boundary P w) j=Timing.warning P) :
    j%8=2 := by
  have b := (ForwardLoom.Trio.high P w j).mpr (warn_triple a).1
  have g : (config (table P) (init w) j).phase=cursor (table P) j :=
    HiddenTile.Ivy.Fifo.phase (ForwardLoom.Trio.alive b)
  change config (table P) (init w) j=Timing.warning P at a
  rw [a] at g
  exact congrArg Fin.val g.symm

end Rule30.TrackChime
