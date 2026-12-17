import Rule30.BobbinContactResult
import Rule30.RawCounter

/-! The first k actual tap values form a complete k-bit coordinate system on each clock phase. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Parity
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Ruler (frame)
open RawCounter (parity mixed)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000

variable {x y : Row} {a b : Bool} {u v w : Word} {i j k m n p q r s t : Nat}

variable (c : Clock)

def date (q m : Nat) := q+c.P*m
def state (q m : Nat) := frame c.x (date c q m)
def digit (q m j : Nat) := state c q m (c.tap j)
def word (q m k : Nat) := List.ofFn fun i : Fin k => digit c q m i.val
def lookup (w : Word) (i : Nat) := (w[i]?).getD false
def seek (q : Nat) (w : Word) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let j := seek q w k
    if digit c q j k=lookup w k then j else j+2^k

theorem jump (q m k : Nat) :
    Rightmost (state c q (m+2^k)) (state c q m) (c.tap k) := by
  have h := Ruler.front (c.change k) (date c q m)
  rw [Queue.Fast.Clock.row,←Ruler.add,Nat.add_comm (c.P*2^k)] at h
  rw [state,show date c q (m+2^k)=date c q m+c.P*2^k by unfold date;rw [Nat.mul_add];omega]
  exact h

theorem toggle (q m k : Nat) :
    digit c q (m+2^k) k=(!digit c q m k) := Bool.eq_not_of_ne (jump c q m k).1

theorem preserved (q m : Nat) (l : i<k) : digit c q (m+2^k) i=digit c q m i :=
  (jump c q m k).2 _ (c.decreasing l)

theorem length (q m k : Nat) : (word c q m k).length=k := List.length_ofFn

theorem snoc (q m k : Nat) : word c q m (k+1)=word c q m k++[digit c q m k] := by
  apply List.ext_getElem
  · simp [length]
  intro j h _
  rw [length] at h
  by_cases l : j<k
  · rw [List.getElem_append_left (by rw [length];omega)]
    simp only [word,List.getElem_ofFn]
  rw [List.getElem_append_right (by rw [length];omega)]
  simp only [word,List.getElem_ofFn,List.length_ofFn,show j=k by omega,Nat.sub_self,List.getElem_cons_zero]

theorem stable (q m k : Nat) : word c q (m+2^k) k=word c q m k := by
  apply List.ext_getElem
  · rw [length,length]
  intro j h _
  rw [length] at h
  simp [word,preserved _ _ _ h]

theorem search (q : Nat) (w : Word) (k : Nat) :
    seek c q w k<2^k ∧ ∀ i<k,digit c q (seek c q w k) i=lookup w i := by
  induction k with
  | zero => exact ⟨by rw [seek];decide,fun _ l => by omega⟩
  | succ k ih =>
    obtain ⟨h,f⟩ := ih
    rw [seek,Nat.pow_succ]
    split
    · rename_i g
      refine ⟨by omega,fun i l => ?_⟩
      by_cases e : i=k
      · rw [e,g]
      exact f _ (by omega)
    rename_i g
    refine ⟨by omega,fun i l => ?_⟩
    by_cases e : i=k
    · rw [e,toggle,Bool.eq_not_of_ne g,Bool.not_not]
    exact (preserved _ _ _ (by omega : i<k)).trans (f _ (by omega))

theorem found (q : Nat) (w : Word) :
    word c q (seek c q w w.length) w.length=w := by
  apply List.ext_getElem
  · rw [length]
  intro i _ h
  have e := (search c q w w.length).2 _ h
  simpa [word,lookup,List.getElem?_eq_getElem h] using e

end Rule30.ForwardLoom.Bobbin.Fifo.Parity
