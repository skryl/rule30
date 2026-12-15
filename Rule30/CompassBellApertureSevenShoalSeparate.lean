import Rule30.CompassBellApertureSevenShoalCross
import Rule30.CompassRingColorUpper
import Rule30.CompassTriadFinite

/-!
Nonregularity on the literal binary input tapes. The same two
operand cells, XOR selection and any even number of final negations
work for all pairs. No distinguishing cut moves any data into the
opposite portion of the tape.
-/
namespace Rule30.Watched.Control.Seven.Edge.Shoal
open Rotor.Front.Pair.Compass.Triad (numbers)
open Rotor.Front.Pair.Compass.Ring.Peak.Color (regular observable upper)
open Tag (Bits)

namespace Counter

def word := Twelve.Quarter.Pair.load false false
def invert (z : Nat) := List.replicate (2*z) (Store.Instruction.nand true)
def pair (k z n m : Nat) := tape k 6 (4*n) (4*m) word (invert z)
def amount (z n m : Nat) := size 6 (4*n) (4*m) word (invert z)

theorem waiting (z : Nat) : Store.verdict (invert z) false=none := by
  induction z with
  | zero => rfl
  | succ z ih =>
    rw [invert,Nat.mul_succ,List.replicate_succ,List.replicate_succ,Store.verdict,
      if_neg (by decide),Store.verdict,if_neg (by decide)]
    change ((Store.verdict (invert z) false).map _).map _=none
    rw [ih];rfl

theorem distinct {z n m k : Nat} (u : amount z n m≤2^k) :
    reaches (pair k z n m) ↔ n≠m := by
  have p : Twelve.Quarter.Pair.Has word false false :=
    Twelve.Quarter.Pair.encode false false 0
  have e : value 6 false false (4*m)=false := by
    rw [value,Twelve.Quarter.first,Twelve.Quarter.second,
      decide_eq_true (by simp;omega),decide_eq_true (by simp;omega)]
    rfl
  rw [pair,exact p u,event,e,waiting]
  split
  · simp;omega
  split
  · simp;omega
  simp;omega

private theorem bound (N : Nat) (f : Nat → Nat) : ∃ k,∀ i<N,f i≤k := by
  induction N with
  | zero => exact ⟨0,by omega⟩
  | succ N ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨k+f N,fun i u => ?_⟩
    by_cases e : i=N
    · subst i;omega
    have := h i (by omega)
    omega

theorem separate (z d : Nat) {L : Bits → Prop}
    (labels : ∀ k n m,d≤n → d≤m → amount z n m≤2^k → (L (pair k z n m) ↔ n≠m)) :
    ¬regular L := by
  rintro ⟨S,⟨count⟩,init,step,flag,ok⟩
  let N := d+count.size+1
  let f (i : Nat) := Classical.choose (bound N (amount z i))
  obtain ⟨k,v⟩ := bound N f
  let pos (i : Nat) := (commands k (program 6 (4*(d+i)) (invert z))).foldl step init
  let tail (j : Nat) := payload (right (4*(d+j)) word)
  have test (i j : Nat) (u : i<count.size+1) (w : j<count.size+1) :
      flag ((tail j).foldl step (pos i))=true ↔ i≠j := by
    have a : amount z (d+i) (d+j)≤2^k := by
      have b : amount z (d+i) (d+j)≤f (d+i) :=
        Classical.choose_spec (bound N (amount z (d+i))) _ (by unfold N;omega)
      exact Nat.le_trans (Nat.le_trans b (v _ (by unfold N;omega)))
        (Nat.le_of_lt Nat.lt_two_pow_self)
    rw [show (tail j).foldl step (pos i)=(pair k z (d+i) (d+j)).foldl step init
      by rw [pair,cut,List.foldl_append],ok,labels _ _ _ (by omega) (by omega) a]
    omega
  suffices count.size+1≤count.size by omega
  apply numbers (fun i => count.index (pos i)) _ _ (fun _ _ => count.below _)
  intro i j u w e
  apply Classical.byContradiction
  intro h
  have a := (test i j u w).mpr h
  rw [count.distinct _ _ e] at a
  exact (test j j w w).mp a rfl

end Counter

def detects (v : Bits) := (detector control).eventually ((code 0).row v)

theorem nonregular : ¬regular reaches :=
  Counter.separate 0 0 (fun _ _ _ _ _ p => Counter.distinct p)

theorem noColor : ¬observable reaches := fun h => nonregular (upper h)

theorem emptyNonregular : ¬regular empty :=
  Counter.separate 0 0 (fun _ _ _ _ _ p => (compilation _).symm.trans (Counter.distinct p))

theorem physical : ¬regular detects := by
  apply Counter.separate 0 0
  intro k n m _ _ p
  rw [detects,Counter.pair,Counter.encoded,seen]
  obtain ⟨_,_,a⟩ := Counter.path (g:=6) (n:=4*n) (m:=4*m) (x:=Counter.word)
    (ops:=Counter.invert 0) p
  exact a.correct.symm.trans (Counter.distinct p)

end Rule30.Watched.Control.Seven.Edge.Shoal
