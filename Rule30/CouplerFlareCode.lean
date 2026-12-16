import Rule30.CouplerFlareRead

/-! Four later bits at the same site determine the four generated
values exactly across all sixteen replacements. -/
namespace Rule30.Coupler.FlareMark
open Rotor.Front.Pair.Compass
open Queue
open Queue.Fast (Clock Top)
open Queue.Tower.Sentry.Canal.Refrain (program current marked mark agrees active)
open Queue.Flare
open Center.Reverse (word short)
open Center (word_bit)
open Pulse (Word)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option Elab.async false


def unpack : Bool → Bool → Bool → Bool → Fault
  | false, false, false, false => 0
  | true, false, true, true => 1
  | true, false, false, true => 2
  | false, false, true, false => 3
  | false, true, true, false => 4
  | false, false, true, true => 5
  | false, true, false, false => 6
  | true, false, true, false => 7
  | false, true, true, true => 8
  | true, true, true, false => 9
  | true, true, true, true => 10
  | true, true, false, false => 11
  | false, false, false, true => 12
  | false, true, false, true => 13
  | true, false, false, false => 14
  | true, true, false, true => 15

def decode (y : Nat → Row) (t : Nat) :=
  unpack (y (t+272) 2) (y (t+286) 2) (y (t+299) 2) (y (t+339) 2)

def message (z : Nat) := unpack
  ((Ray.walk (combine z) 310).testBit 67) ((Ray.walk (combine z) 324).testBit 53)
  ((Ray.walk (combine z) 337).testBit 40) ((Ray.walk (combine z) 377).testBit 0)

theorem convert {x : Row} {z : Nat} (a : Armed x (site 0)) (h : Top x (site 0) z) :
    decode (run x) 38=message z := by
  have v := joined a h
  have p : run x 310 2=(Ray.walk (combine z) 310).testBit 67 := v.run 310 67
  have q : run x 324 2=(Ray.walk (combine z) 324).testBit 53 := v.run 324 53
  have r : run x 337 2=(Ray.walk (combine z) 337).testBit 40 := v.run 337 40
  have s : run x 377 2=(Ray.walk (combine z) 377).testBit 0 := v.run 377 0
  change unpack (run x 310 2) (run x 324 2) (run x 337 2) (run x 377 2)=_
  rw [p,q,r,s]
  rfl

def decodes (f : Fault) :=
  Rounds.waits (fun z => message z == f) (slot f) (walkEdit f 6)

theorem allValues (f : Fault) : decodes f=true := by
  have cases : f=0 ∨ f=1 ∨ f=2 ∨ f=3 ∨ f=4 ∨ f=5 ∨ f=6 ∨ f=7 ∨
      f=8 ∨ f=9 ∨ f=10 ∨ f=11 ∨ f=12 ∨ f=13 ∨ f=14 ∨ f=15 := by
    revert f;decide +kernel
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Rule30.Coupler.FlareMark
