import Rule30.BobbinEchoLogical

/-! Both generated highs are present together. A physical change to either or both can trigger 011. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Echo
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (alarm reports pin due point physical)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {w : Word} {i j k m n p r s t d : Nat}

open CyclicScan.Duet (change)

def changeBoth (n t : Nat) (a b : Bool) :=
  change (change (actual n t) (site n t 13) (!b)) (site n t 0) (!a)

theorem left (n t : Nat) (b : Bool) :
    Rightmost (changeBoth n t false b) (actual n t) (site n t 0) := by
  have m : site n t 13<site n t 0 := by rw [coordinates,coordinates];omega
  constructor
  · rw [changeBoth,change.bit,change.other _ _ _ (by omega),show (!false)=true by rfl,
      Bool.xor_true];simp
  intro j h
  rw [changeBoth,change.other _ _ _ (by omega),change.other _ _ _ (by omega)]

theorem right (n t : Nat) :
    Rightmost (changeBoth n t true false) (actual n t) (site n t 13) := by
  have u : ∀ z : Row,change z (site n t 0) (!true)=z := by
    intro z
    funext j
    by_cases l : j=site n t 0
    · rw [l,change.bit,show (!true)=false by rfl,Bool.xor_false]
    exact change.other _ _ _ l
  rw [changeBoth,u]
  constructor
  · rw [change.bit,show (!false)=true by rfl,Bool.xor_true];simp
  exact fun j h => change.other _ _ _ (by omega)

theorem ordinary (n t : Nat) : changeBoth n t true true=actual n t := by
  have u : ∀ (z : Row) (i : Int),change z i (!true)=z := by
    intro z i
    funext j
    by_cases l : j=i
    · rw [l,change.bit,show (!true)=false by rfl,Bool.xor_false]
    exact change.other _ _ _ l
  rw [changeBoth,u,u]

theorem fromRay (h : Rightmost x (actual n s) (site n s d)) (g : openPhase d)
    (l : s≤due n+d) : reports (run x) (due n+d-s) := by
  have a (u : Nat) : Rightmost (run x u) (actual n (s+u)) (site n (s+u) d) := by
    have f := h.after u
    rw [actual,←run_add,show site n s d+↑u=site n (s+u) d by rw [coordinates,coordinates];omega] at f
    exact f
  have f := a (due n+d-s)
  rw [Nat.add_sub_of_le l,show site n (due n+d) d=0 by rw [coordinates];omega] at f
  obtain ⟨u,v,w⟩ := chime n g
  constructor
  · rw [Crossing.fires,Bool.eq_not_of_ne f.1,u,f.2 1 (by decide),f.2 2 (by decide),v,w]
    decide
  intro t e
  have b := (a t).2
  rw [Crossing.fires,b 0 (by rw [coordinates];omega),b 1 (by rw [coordinates];omega),
    b 2 (by rw [coordinates];omega),←Crossing.fires]
  exact Crossing.quiet _ _

theorem response (a b : Bool) (l : s≤due n) :
    let x := changeBoth n s a b
    ((a && b)=false → reports (run x) (due n+(if a then 13 else 0)-s)) ∧
      ((a && b)=true → ∀ t,¬alarm.fires (run x t)) := by
  constructor
  · intro e
    cases a
    · exact fromRay (left n s b) (by unfold openPhase;decide) (by omega)
    cases b
    · exact fromRay (right n s) (by unfold openPhase;decide) (by omega)
    contradiction
  intro g t
  rw [Bool.and_eq_true] at g
  obtain ⟨rfl,rfl⟩ := g
  rw [ordinary,actual,←run_add]
  exact Crossing.quiet _ _

end Rule30.ForwardLoom.Bobbin.Fifo.Echo
