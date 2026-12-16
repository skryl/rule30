import Rule30.CouplerBadgeWrite

/-! Write false and then the next data bit to continue.
Write true to end. Equality on the shorter band at arbitrary
and unrelated ages forces equality of the messages. -/
namespace Rule30.Coupler.Badge
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Ruler (frame)
open QueueVeto.Stride (density oddPart)
set_option maxHeartbeats 340000
set_option maxRecDepth 5200
set_option Elab.async false

def extend (s : Word) : Word → Word
  | [] => slot s true
  | b::w => extend (slot (slot s false) b) w

def tag := extend [false]

theorem size (s w : Word) : (extend s w).length=s.length+6*w.length+3 := by
  induction w generalizing s with
  | nil => rw [extend,length];simp
  | cons b w ih => rw [extend,ih,length,length,List.length_cons];omega

theorem width (w : Word) : (tag w).length=6*w.length+4 := by
  rw [tag,size,show [false].length=1 by rfl];omega

variable {x y : Row} {s u w : Word} {b : Bool} {t v : Nat}

theorem parent (h : Holds x (slot s b)) : Holds x s := by
  intro i l
  exact (h i (by rw [length];omega)).trans (inherits s _ i l)

theorem root (h : Holds x (extend s u)) : Holds x s := by
  induction u generalizing s with
  | nil => exact parent h
  | cons b u ih => rw [extend] at h;exact parent (parent (ih h))

theorem unique (n : 1≤s.length)
    (h : Holds x (extend s u)) (k : Holds y (extend s w))
    (e : same (frame x t) (frame y v) (min (extend s u).length (extend s w).length)) :
    u=w := by
  induction u generalizing s w with
  | nil =>
    cases w with
    | nil => rfl
    | cons b w =>
      rw [extend] at k
      have g := agree n h (parent (root k)) (e.shrink (by rw [size,size];omega))
      contradiction
  | cons b u ih =>
    rw [extend] at h
    cases w with
    | nil =>
      have g := agree n (parent (root h)) k (e.shrink (by rw [size,size];omega))
      contradiction
    | cons c w =>
      rw [extend] at k
      have p : 1≤(slot s false).length := by rw [length];omega
      have g := agree p (root h) (root k)
        (e.shrink (by rw [length,size,size,List.length_cons,List.length_cons];omega))
      subst c
      rw [extend,extend] at e
      rw [ih (by rw [length,length];omega) h k e]

theorem decode (h : Holds x (tag u)) (k : Holds y (tag w))
    (e : same (frame x t) (frame y v) (6*min u.length w.length+4)) : u=w :=
  unique (s:=[false]) (by decide) h k (e.shrink (by rw [size,size,show [false].length=1 from rfl];omega))

end Rule30.Coupler.Badge
