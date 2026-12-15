import Rule30.ForwardLoomMedianSource

/-! A fooling set with two cuts. The copied outer field is
allowed on both sides of the inner one. -/
namespace Rule30.ForwardLoom.Median
open Sieve (Bits token tail)
open Rotor.Front.Pair.Compass
open Ring.Peak.Color (Count regular)
open SparseTag (pattern sizeCount)

def left (u : Bits) := u.flatMap unit
def right (d : Nat) (u : Bits) := ((u.map (!·))++steady d).flatMap unit
def middle (d : Nat) (v : Bits) := right d v ++ (tail (2^d)++token .E) ++ left v

theorem split (d : Nat) (u v : Bits) : raw d u v=left u++middle d v++right d u := by
  simp [raw,strip,loose,left,middle,right,List.flatMap_append,List.append_assoc]

theorem bound {S : Type} (c : Count S) (init : S) (step : S → Bool → S) (flag : S → Bool)
    (d : Nat) (ok : ∀ u v, Fits d u v →
      (flag ((raw d u v).foldl step init)=true ↔ Reaches (beginAt d u v))) :
    width d+1≤c.size*c.size := by
  let n := width d
  let w (i : Nat) := pattern n i
  let a (i : Nat) := (left (w i)).foldl step init
  let b (i : Nat) := (middle d (w i)).foldl step (a i)
  have test (i j : Nat) (hi : i≤n) (hj : j≤n) :
      flag ((right d (w i)).foldl step ((middle d (w j)).foldl step (a i)))=true ↔ i=j := by
    have e : Fits d (w i) (w j) := ⟨(sizeCount hi).1,(sizeCount hj).1⟩
    have h := (ok _ _ e).trans (source e)
    rw [split,List.foldl_append,List.foldl_append,show (w i).count true=i from (sizeCount hi).2,
      show (w j).count true=j from (sizeCount hj).2] at h
    exact h
  let s := c.pair c
  apply Triad.numbers (fun i => s.index (a i,b i)) _ _ (fun i _ => s.below _)
  intro i j l m h
  have e := s.distinct _ _ h
  have g : a i=a j := congrArg Prod.fst e
  have f : b i=b j := congrArg Prod.snd e
  have z : i≤n := by unfold n;omega
  apply (test i j z (by unfold n;omega)).mp
  rw [g,←show b j=(middle d (w j)).foldl step (a j) from rfl,←f]
  exact (test i i z z).mpr rfl

theorem nonregular {L : Bits → Prop} (g : ∀ d u v, Fits d u v →
    (L (raw d u v) ↔ Reaches (beginAt d u v))) : ¬regular L := by
  rintro ⟨S,⟨c⟩,init,step,flag,a⟩
  let m := c.size*c.size
  have z := bound c init step flag (2*m) fun u v h => (a _).trans (g _ _ _ h)
  have f := Nat.lt_two_pow_self (n:=2*m)
  have e := Nat.pow_le_pow_left (show 2≤3 by decide) (2*m)
  unfold width at z
  unfold m at *
  omega

end Rule30.ForwardLoom.Median
