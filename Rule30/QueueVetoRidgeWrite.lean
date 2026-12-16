import Rule30.QueueVetoRidgeBoard

/-! Physical placement of a prescribed finite list of future masks.
Every rank strictly decreases. Changing its own site preserves
that rank and leaves all lower-numbered slots unchanged. -/
namespace Rule30.QueueVeto.Ridge
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Race (answer due)

namespace Board

variable {a b : Bool} (u : Board a b)

def atIndex (k : Nat) := u.raw (u.rank (900+k))

def place (k : Nat) (v : Bool) : Board a b where
  raw := fun x => if x=u.rank (900+k) then v else u.raw x
  width := u.width+(14-u.rank (900+k)).toNat
  lower := by
    intro x h
    rw [if_neg (by omega)]
    exact u.lower x (by omega)
  upper := by
    intro x h
    have g := u.safe (j:=900+k) (by omega)
    rw [if_neg (by omega)]
    exact u.upper x h

theorem sameRank {j k : Nat} (v : Bool) (h : j≤900+k) :
    (u.place k v).rank j=u.rank j := by
  apply ((u.place k v).edge j).unique
  apply Ruler.Logic.replicates (u.edge j)
  intro x l
  have := u.nonincreasing h
  exact if_neg (by omega)

theorem here (k : Nat) (v : Bool) : (u.place k v).atIndex k=v := by
  rw [atIndex,u.sameRank _ (Nat.le_refl _)]
  exact if_pos rfl

theorem old {j k : Nat} (v : Bool) (h : j<k) : (u.place k v).atIndex j=u.atIndex j := by
  have g := u.decrease (900+j)
  have l := u.nonincreasing (j:=900+j+1) (k:=900+k) (by omega)
  rw [atIndex,u.sameRank _ (by omega)]
  exact if_neg (by omega)

def write (u : Board a b) (k : Nat) : Word → Board a b
  | [] => u
  | c::w => (u.place k c).write (k+1) w

theorem stable {j k : Nat} (h : j<k) (w : Word) : (u.write k w).atIndex j=u.atIndex j := by
  induction w generalizing k u with
  | nil => rfl
  | cons c w ih =>
    rw [write,ih _ (by omega),old _ _ h]

theorem written {j : Nat} {v : Bool} {w : Word} (k : Nat) (h : w[j]?=some v) :
    (u.write k w).atIndex (k+j)=v := by
  induction w generalizing u j k with
  | nil => simp at h
  | cons c w ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      rw [write,stable _ (by omega)]
      exact (u.here k c).trans h
    | succ j =>
      rw [List.getElem?_cons_succ] at h
      rw [write,show k+(j+1)=k+1+j by omega]
      exact ih _ _ h

end Board

def twice : Word → Word
  | [] => []
  | b::w => b::b::twice w

theorem copied {j d : Nat} {v : Bool} {w : Word} (h : w[j]?=some v) (l : d≤1) :
    (twice w)[d+2*j]?=some v := by
  induction w generalizing j with
  | nil => simp at h
  | cons b w ih =>
    cases j with
    | zero =>
      have e : b=v := by simpa using h
      rcases (show d=0 ∨ d=1 by omega) with f|f <;> rw [e,f] <;> rfl
    | succ j =>
      rw [List.getElem?_cons_succ] at h
      rw [twice,show d+2*(j+1)=d+2*j+1+1 by omega,List.getElem?_cons_succ,
        List.getElem?_cons_succ,ih h]

def install (a b : Bool) (w : Word) := (Board.start a b).write 0 (twice (code w))

theorem maskAt (a b : Bool) {w : Word} {j d : Nat} {v : Bool}
    (h : (code w)[j]?=some v) (l : d≤1) :
    (install a b w).atIndex (d+2*j)=v := by
  simpa only [Nat.zero_add] using (Board.start a b).written 0 (copied h l)

end Rule30.QueueVeto.Ridge
