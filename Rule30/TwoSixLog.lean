import Rule30.TwoRaySeparate
import Rule30.TwoSixSignal

/-!
A self-delimiting log of three-bit letters on moving dyadic rays.
Digits use 0 through 5, label runs use 6, and 7 ends the log.
An optional raw header precedes the log. Every address is recovered
from the current board, and the current end is the first 7.
-/
namespace Rule30.Two.Six.Log
open Ray.Field (Board Calibrated)
open Ruler (frame)

def triple (b c d : Bool) := b.toNat+2*c.toNat+4*d.toNat

theorem decode (n : Nat) (l : n<8) :
    triple (n.testBit 0) (n.testBit 1) (n.testBit 2)=n := by
  exact (show ∀ m : Fin 8, triple (m.val.testBit 0) (m.val.testBit 1)
    (m.val.testBit 2)=m.val by decide) ⟨n,l⟩

def address (o j : Nat) := o+3*j
def cell (s : Board) (o j : Nat) :=
  let i := address o j
  triple (s.read i) (s.read (i+1)) (s.read (i+2))

def legal (w : List Nat) := ∀ d∈w, d<7

structure Holds (s : Board) (o : Nat) (w : List Nat) : Prop where
  good : Calibrated s
  symbols : legal w
  word : ∀ j (h : j<w.length), cell s o j=w[j]
  endAt : cell s o w.length=7

def limit (s : Board) (o : Nat) :=
  Odometer.first (fun j => decide (cell s o j=7)) s.width

def payload (s : Board) (o : Nat) :=
  List.ofFn (fun j : Fin (limit s o) => cell s o j.val)

variable {s : Board} {o : Nat} {w : List Nat}

theorem Holds.fuel (h : Holds s o w) : address o w.length+2≤s.width := by
  have p := h.endAt
  have u : s.read (address o w.length+2)=true := by
    exact (show ∀ a b c : Bool, triple a b c=7 → c=true by decide) _ _ _ p
  have b : s.tap 0≤14 := by
    by_cases a : s.tap 0≤14
    · exact a
    have g := (h.good.after (1*2^0)).empty _ (by omega : 14<s.tap 0)
    exact False.elim ((h.good.rays 0).1 (g.trans (h.good.empty _ (by omega)).symm))
  obtain ⟨l,c,e⟩ := h.good.endAt
  have k := h.good.rays.upper (address o w.length+2)
  by_cases a : address o w.length+2≤s.width
  · exact a
  rw [Board.read,e.2 _ (by omega)] at u
  contradiction

theorem Holds.limit (h : Holds s o w) : Log.limit s o=w.length := by
  let g (j : Nat) := decide (cell s o j=7)
  let n := Log.limit s o
  obtain ⟨_,p,q⟩ := Odometer.first_spec g s.width
  have b := h.fuel
  unfold address at b
  by_cases a : w.length<n
  · have u : g w.length=false := p _ a
    simp [g,h.endAt] at u
  by_cases l : n=w.length
  · exact l
  have e : n<w.length := by omega
  have z : g n=false := by
    have v := h.symbols _ (List.getElem_mem e)
    unfold g
    rw [h.word n e,decide_eq_false (by omega)]
  have u : n=s.width := q z
  omega

theorem Holds.read (h : Holds s o w) : payload s o=w := by
  rw [payload,h.limit]
  apply List.ext_getElem
  · exact List.length_ofFn
  intro i _ l
  rw [List.getElem_ofFn]
  exact h.word _ l

end Rule30.Two.Six.Log
