import Rule30.ForwardLoomStrikeSecond

/-! The parity of the length parameter picks the positive
reference on the only split where the hidden selector matters. -/
namespace Rule30.SparseTag.Strike
open Offset (raw central chosen)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (elapsed state)
open Rotor.Front.Pair.Compass.Queue (launch)
open Depth (Walk)

def beta (l : Nat) := decide (l%2=1)
def index (d l : Nat) := Select.base d (central l)+
  (98*Offset.last l+42*(beta l).toNat+73)
def line (l : Nat) := payload (Offset.last l) (beta l)
def reference (d l : Nat) := Select.raw d (central l) (beta l)
def address (d l : Nat) := 3*index d l
def rank (d l : Nat) := launch (address d l) (line l)
def age (d l : Nat) := rank d l-launch 0 (reference d l)

variable (d l m n : Nat) (b : Bool)

theorem parityEq : (beta l).toNat=l%2 := by
  unfold beta
  by_cases h : l%2=1 <;> simp [h] <;> omega

theorem split : Offset.first l=Offset.last l+(beta l).toNat := by
  rw [parityEq,Offset.first,Offset.last];omega

theorem sensitivity (h : chosen m n) :
    (b=beta (m+n) ↔ m+b.toNat≠n+1) := by
  unfold beta
  unfold chosen at h
  cases b <;> simp <;> omega

theorem length : (reference d l).length=Offset.size d l := by
  rw [reference,Select.length,Offset.representative]

theorem walk : Walk (CTS.initial program (reference d l)) (index d l) (atPhase 3 (line l)) := by
  have t := (Select.ready d (central l) (beta l)).compose
    (Walk.pass (first (Offset.first l) (Offset.last l) (beta l)))
  rw [central,split] at t
  have a := t.compose (finish (Offset.last l) (beta l))
  rw [←Nat.add_assoc, Nat.add_assoc, Nat.add_assoc,←Nat.add_assoc _ _ 3,extra] at a
  unfold reference index line
  rw [central,split]
  exact a

theorem path : Couple.Path target (reference d l) (index d l) :=
  fun j h => ⟨(walk d l).live (by simp [atPhase,line,payload]) j h,(walk d l).2 j h⟩

theorem generated :
    state program (reference d l) (index d l)=atPhase 3 (line l) := (walk d l).1

theorem marked : Mark (state program (reference d l) (index d l)) := by
  rw [generated];exact ⟨rfl,rfl⟩

theorem ageEq : age d l=elapsed program (reference d l) (index d l) := by
  rw [elapsed,generated];rfl

theorem arrival :
    launch 0 (reference d l)+age d l=launch (3*index d l) (line l) := by
  have e := (Focus.Path.reaches (p:=program) (path d l).live).2
  rw [generated] at e
  rw [ageEq]
  exact e

end Rule30.SparseTag.Strike
