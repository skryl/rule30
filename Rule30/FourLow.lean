import Rule30.FourBounds

/-!
The two lowest digits perform a complete cycle at eight-tick
intervals. The same pair of cells shows the corresponding answers
again at the common read dates of the large register.
-/
namespace Rule30.Four
open Packet Plan.Packed
open Diamond (Digits number)
open Diagonal.Packets.Ground (right)

theorem value (d : Digits) : number d 2=low (d 0) (d 1) := by
  simp [number,low]

def residue (u v : Bool) (j : Nat) := (low u v+4-j)%4

theorem low_value (d : Digits) (j : Nat) (h : j≤4) :
    low (sub d j 0) (sub d j 1)=residue (d 0) (d 1) j := by
  have z := (crossing d 2 j h).1
  have ht := below (sub d j) 2
  rw [value,value,show 2^2=4 by decide] at z
  rw [value,show 2^2=4 by decide] at ht
  unfold residue
  split at z <;> omega

theorem two (a b c d : Bool) (h : low a b=low c d) : a=c ∧ b=d := by
  decide +revert

def pair (r : Row) (t : Nat) := low (right r t 24) (right r t (-125))

theorem head_more (u v : Bool) (p : Digits) (n : Nat) :
    Has (seed u v p) (-452) n (front u v) := by
  intro i _
  have e : front u v &&& ones 532=front u v := by cases u <;> cases v <;> decide
  rw [seed,if_neg (by omega),e,show ((-452:Int)+↑i+452).toNat=i by omega]

private theorem exact_pair (u v : Bool) (p : Digits) (t : Nat) :
    pair (seed u v p) t=low ((evolve (front u v) t).testBit 476)
      ((evolve (front u v) t).testBit 327) := by
  have z := (head_more u v p (532+2*t)).after (m:=532) t (by omega)
  rw [pair,z _ (by decide),z _ (by decide),right,right]
  congr 2 <;> omega

def localDate (j : Nat) := 100+8*j

namespace Cert
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem small (u v : Bool) (j : Fin 5) :
    let a := evolve (front u v) (localDate j.val)
    low (a.testBit 476) (a.testBit 327)=residue u v j.val := by decide +revert +kernel

theorem later (u v : Bool) (j : Fin 5) :
    let a := evolve (front u v) (date j.val)
    low (a.testBit 476) (a.testBit 327)=residue u v j.val := by decide +revert +kernel

end Cert

theorem local_cycle (u v : Bool) (p : Digits) (j : Nat) (h : j≤4) :
    pair (seed u v p) (localDate j)=residue u v j := by
  rw [exact_pair]
  exact Cert.small u v ⟨j,by omega⟩

theorem low_cycle (u v : Bool) (p : Digits) (j : Nat) (h : j≤4) :
    pair (seed u v p) (date j)=residue u v j := by
  rw [exact_pair]
  exact Cert.later u v ⟨j,by omega⟩

theorem low_digits (d p : Digits) (j : Nat) (h : j≤4) :
    right (seed (d 0) (d 1) p) (date j) 24=sub d j 0 ∧
    right (seed (d 0) (d 1) p) (date j) (-125)=sub d j 1 :=
  two _ _ _ _ ((low_cycle _ _ p _ h).trans (low_value d _ h).symm)

end Rule30.Four
