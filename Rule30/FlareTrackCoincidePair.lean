import Rule30.FlareTrackCoincideSparse
import Rule30.FlareTrackCoincideAll

/-! Two binary inputs give different raw commands, including a generated Y record, on every choice of the payload. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Coincidence
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Flare.Coincide
set_option Elab.async false
variable {P w : Word} {q : CTS.Program} {x : Row} {d r n j : Nat}

namespace Pair

def slots (j : Nat) : Option Nat :=
  let k := 5*(j/7)
  match j%7 with
  | 0 => some k
  | 2 => some (k+1)
  | 3 => some (k+2)
  | 4 => some (k+3)
  | 6 => some (k+4)
  | _ => none

theorem covers (i : Nat) : ∃ j,slots j=some i := by
  rcases (by omega : i%5=0 ∨ i%5=1 ∨ i%5=2 ∨ i%5=3 ∨ i%5=4) with h|h|h|h|h
  · exact ⟨7*(i/5),by unfold slots;rw [show 7*(i/5)%7=0 by omega];dsimp;congr 1;omega⟩
  · exact ⟨7*(i/5)+2,by unfold slots;rw [show (7*(i/5)+2)%7=2 by omega];dsimp;congr 1;omega⟩
  · exact ⟨7*(i/5)+3,by unfold slots;rw [show (7*(i/5)+3)%7=3 by omega];dsimp;congr 1;omega⟩
  · exact ⟨7*(i/5)+4,by unfold slots;rw [show (7*(i/5)+4)%7=4 by omega];dsimp;congr 1;omega⟩
  exact ⟨7*(i/5)+6,by unfold slots;rw [show (7*(i/5)+6)%7=6 by omega];dsimp;congr 1;omega⟩

def front (z : CTS.Config q) (i : Nat) :=
  (iterateSource CTS.next z i).tape.head?.getD false

def three (z : CTS.Config q) (i : Nat) :=
  (front z (8*i+22)).toNat+2*(front z (8*i+12)).toNat+4*(front z (8*i+2)).toNat

def start (P : Word) (b : Bool) := boundary P [false,b]

def letters (b : Bool) := [0,(!b).toNat,4,0,0,0,7]


def spare (z : CTS.Config (Shape.table [])) :=
  if z.phase.val=5 then !(z.tape.head?.getD false) else true

def replace (P : Word) (z : CTS.Config (Shape.table [])) : CTS.Config (Shape.table P) :=
  ⟨⟨z.phase.val,z.phase.isLt⟩,z.tape⟩

private theorem rule (P : Word) (i : Fin 8) (e : i.val≠5) :
    (Shape.table P).rules i=(Shape.table []).rules i := by
  obtain ⟨i,h⟩ := i
  change i<8 at h
  change i≠5 at e
  rcases (by omega : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=6 ∨ i=7) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem interchangeable (P : Word) (z : CTS.Config (Shape.table [])) (e : spare z=true) :
    CTS.next (replace P z)=replace P (CTS.next z) := by
  obtain ⟨i,w⟩ := z
  cases w with
  | nil => rfl
  | cons a w =>
    cases a
    · rfl
    have d : i.val≠5 := by intro f;simp [spare,f] at e
    simp only [replace,CTS.next,if_true]
    have f : (Shape.table P).rules ⟨i.val,i.isLt⟩=(Shape.table []).rules i := rule P i d
    rw [f]
    rfl

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem valid : ∀b : Bool,∀ i : Fin 80,spare (iterateSource CTS.next (start [] b) i.val)=true := by
  decide +kernel

theorem equivalent (P : Word) (b : Bool) (j : Nat) (e : j≤80) :
    iterateSource CTS.next (start P b) j=replace P (iterateSource CTS.next (start [] b) j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Code.plus,Code.plus,ih (by omega)]
    exact interchangeable P _ (valid b ⟨j,by omega⟩)

theorem readAt (P : Word) (b : Bool) (j : Nat) (e : j≤80) :
    front (start P b) j=front (start [] b) j := by rw [front,equivalent P b j e];rfl

set_option maxRecDepth 6000 in
theorem values (P : Word) (b : Bool) (j : Nat) (e : j<7) :
    three (start P b) j=(letters b)[j]?.getD 0 := by
  have q : ∀a : Bool,∀i : Fin 7,three (start [] a) i.val=(letters a)[i.val]?.getD 0 :=
    by decide +kernel
  rw [three,readAt P b _ (by omega),readAt P b _ (by omega),readAt P b _ (by omega)]
  exact q b ⟨j,e⟩

set_option maxRecDepth 6000 in
theorem exhausted (P : Word) (b : Bool) : Ends (start P b) 80 := by
  have q : ∀a : Bool,(iterateSource CTS.next (start [] a) 80).tape=[] ∧
    (iterateSource CTS.next (start [] a) 79).tape≠[] := by decide +kernel
  have f : CTS.halted (iterateSource CTS.next (start P b) 80) := by
    rw [equivalent P b _ (by decide)];exact (q b).1
  have g : ¬CTS.halted (iterateSource CTS.next (start P b) 79) := by
    rw [equivalent P b _ (by decide)];exact (q b).2
  intro k
  constructor
  · intro e
    apply Nat.le_of_not_lt
    intro l
    apply g
    rw [show 79=k+(79-k) by omega,Code.plus]
    exact Timing.sticky e _
  intro e
  rw [show k=80+(k-80) by omega,Code.plus]
  exact Timing.sticky f _

end Pair

end Rule30.DoubleRelay.Bobbin.Track.Coincidence
