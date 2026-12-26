import Rule30.SuccinctTernaryRead
import Rule30.SuccinctSeed

/-!
Independent compact inputs and fixed periodic backgrounds. The
blank record is the western period. There is no preparation time or
run length in a seed. An individual site can be indexed directly
from the three compressed words without expanding any of them.
-/
namespace Rule30.Succinct.Ternary
open RingScan
open ForwardLoom.Bobbin.Relay
open Rail.Profile.TwentyThree.ArrayBit.Parallel
open Field Field.Pair Field.Pair.Prime
open Rail.Profile.Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open SelectMap
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

def streams (u v w : Word) : Stream := fun j => triple (u.bit j) (v.bit j) (w.bit j)

def count (u v w : Word) := max (max u.width v.width) w.width
def spanOf (u v w : Word) := 36+173282*count u v w
def origin (u v w : Word) : Int := 1-↑(spanOf u v w)

def ring (n : Nat) (f : Nat → Bool) (h : 0<n) : Period :=
  ⟨List.ofFn (fun i : Fin n => f i.val),by rw [List.length_ofFn];exact h⟩

theorem atRing (n : Nat) (f : Nat → Bool) (h : 0<n) (j : Nat) :
    (ring n f h).read j=f (j%n) := by
  simp [ring,Period.read,List.get_eq_getElem]

def wallBit (i : Nat) := Complexity.Positive.load (triple false false false)
    (SelectMap.position record i)
def wall := ring 173282 wallBit (by decide)

def seed (u v w : Word) : Seed :=
  ⟨origin u v w,.lit (List.ofFn (fun i : Fin (spanOf u v w) =>
    start (streams u v w) (origin u v w+↑i.val)))⟩

theorem outside (u v w : Word) (j : Nat) (h : count u v w≤j) :
    streams u v w j=triple false false false := by
  unfold count at h
  rw [streams,Word.outside _ _ (by omega),Word.outside _ _ (by omega),
    Word.outside _ _ (by omega)]

theorem direct (s : Stream) (i : Nat) :
    start s (-36-↑i)=
      Complexity.Positive.load (s (i/173282)) (SelectMap.position record (i%173282)) := by
  rw [start,RingScan.row,if_neg (by omega),source,Rec.concat,if_neg (by omega),
    show (-(-36-↑i:Int)).toNat-36=i by omega]
  rfl

theorem right (s : Stream) (p : Int) (h : 0<p) : start s p=false := by
  rw [start,RingScan.row,if_pos h]

theorem left (u v w : Word) (p : Int) (h : p<origin u v w) :
    start (streams u v w) p=wall.read (origin u v w-p-1).toNat := by
  have a := direct (streams u v w) (-36-p).toNat
  unfold origin spanOf at *
  rw [show (-36:Int)-↑(-36-p).toNat=p by omega, outside _ _ _ _ (by omega)] at a
  rw [a,wall,atRing,wallBit]
  congr 2
  omega

theorem exactRow (u v w : Word) : (seed u v w).row wall blank=start (streams u v w) := by
  funext p
  have a : (seed u v w).start=origin u v w := rfl
  have b : (seed u v w).body.width=spanOf u v w := List.length_ofFn
  rw [Seed.row,a]
  split
  next l => exact (left u v w p l).symm
  simp only [b]
  split
  next l =>
    have d : origin u v w+↑(p-origin u v w).toNat=p := by omega
    simp only [seed,Word.bit,Word.lookup,List.getElem?_ofFn,dif_pos l,Option.getD_some,d]
  rw [blank_read,right _ _ (by unfold origin at *;omega)]

end Rule30.Succinct.Ternary
