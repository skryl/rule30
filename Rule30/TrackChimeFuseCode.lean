import Rule30.TrackChimeFuseParity

namespace Rule30.TrackChime.Fuse
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Weave (Machine State)
open Rally (sel spread)
open FanIn (pop Spike)

/-! Vacancies in the first selector output. An emitted one
can occupy offset 15 modulo 16 only on a bank starting at an
offset divisible by 16. The preceding zero moves that residue
onto the next halving grid. -/

def write (w : Word) := w.flatMap (emit bank)
def weight : Word → Nat
  | [] => 0
  | t::v => (if t then 34 else 1)+weight v
def valid (k : Nat) : Word → Bool
  | [] => true
  | t::v => (!t || decide (k%16≠0)) && valid (k+(if t then 34 else 1)) v
def Clear (k : Nat) (v : Word) :=
  ∀i<v.length,(k+i)%16=15 → v[i]?=some false

theorem split (u v : Word) : write (u++v)=write u ++ write v := List.flatMap_append
theorem zeros (n : Nat) : write (Z n)=Z n := emit_zeros _ _
theorem size : bank.length=34 := rfl

theorem written (v : Word) : (write v).length=weight v := by
  induction v with
  | nil => rfl
  | cons t v ih =>
    rw [write,List.flatMap_cons,←write,List.length_append,ih,weight]
    cases t <;> rfl

theorem clear_append {k : Nat} {u v : Word} (p : Clear k u)
    (q : Clear (k+u.length) v) : Clear k (u++v) := by
  intro i s t
  by_cases h : i<u.length
  · rw [List.getElem?_append_left h];exact p i h t
  rw [List.getElem?_append_right (by omega)]
  rw [List.length_append] at s
  exact q _ (by omega) (by omega)

theorem clear_zero (n k : Nat) : Clear k (Z n) := by
  intro i s _
  rw [Z_length] at s
  rw [Z,List.getElem?_replicate,if_pos s]

theorem clear_bank (k : Nat) (h : k%16≠0) : Clear k bank := by
  intro i s u
  rw [size] at s
  have q : ∀j : Fin 34,j.val≠31 → bank[j.val]?=some false := by decide +kernel
  exact q ⟨i,s⟩ (by dsimp;omega)

theorem clear (v : Word) (k : Nat) (h : valid k v=true) : Clear k (write v) := by
  induction v generalizing k with
  | nil => exact clear_zero 0 _
  | cons t v ih =>
    rw [valid,Bool.and_eq_true] at h
    rw [write,List.flatMap_cons,←write]
    apply clear_append
    · cases t
      · exact clear_zero 1 _
      exact clear_bank _ (by simpa using h.1)
    exact ih _ (by cases t <;> exact h.2)

theorem join {u v : Word} (p : Clear 0 u) (l : u.length%16=0) (q : Clear 0 v) :
    Clear 0 (u++v) := by
  apply clear_append p
  intro i s t
  exact q i s (by omega)

def packed (n z : Nat) : Word := List.ofFn fun i : Fin n => z.testBit i.val
def selector (t : Bool) := packed 137
  (if t then 0xbd3a0bf2f46a1dc17b3b0b64e800000000
        else 0xbd3a0bf2f46a1dc17b3b0b64ec6e5481f8)
def tailBits := packed 23 0xe01f8

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem mass (t : Bool) : (write (selector t)).length+528*t.toNat=2480 := by
  rw [written]
  cases t <;> decide +kernel

theorem checked (t : Bool) : Clear 0 (write (selector t)) := by
  apply clear
  cases t <;> decide +kernel

theorem tail_size : (write tailBits).length=320 := by rw [written];decide +kernel
theorem tail_check : Clear 0 (write tailBits) := by apply clear;decide +kernel

end Rule30.TrackChime.Fuse
