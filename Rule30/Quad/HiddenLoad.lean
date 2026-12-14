import Rule30.Quad.HiddenSwitch

/-!
A common left preparation for all stored bits and enable settings.
At release every ray below zero is blank. A flip on a chosen lower ray
at time zero changes the bit delivered there, with arbitrary deeper
data allowed.
-/
namespace Rule30.Quad.Hidden
open Packet Plan.Packed Ruler

def pad : Nat := 0x64be00bb7f15

def patch : Nat :=
  0x3e695b41cf9ce980fe57441d2cc24b3d0eace255a417ab4c251854644cde780889ffd366a27e132ac82acfcbf95566c17d173581f0563ddab111f2c169faf82d9faee3f144c878a1717518f2cb6f4eb888679b38a77426b2ba0b974d7268aa11d04b81477a3f64c3b346ff4461782f6a4b232cb3eb6f9f9ac8cb469a0669f0303590e405e58e5e8cbcbc624e761d545f528207d57e8982daed700c111527d88646190659a71438a941cfa537046d183b6741077656568957f48de87090236c63

def left : Row := fun j => pad.testBit ((j+1541)%48).toNat

def prepare : Row := fun j =>
  if j< -1541 then left j else patch.testBit (j+1541).toNat

def seed (m : Row) (u : Bool) : Row := fun j =>
  if j<0 then prepare j else source m u j

theorem fixedLeft (j : Int) : left (j+48)=left j := by
  rw [left,left,show (j+48+1541)%48=(j+1541)%48 by omega]

theorem tails {m : Row} {n : Nat} (u : Bool)
    (endAt : ∀ i, ↑n≤i → m i=false) (j : Int) :
    (j< -1541 → seed m u j=left j) ∧
    (372*↑n+373≤j → seed m u j=bank blank j) := by
  constructor
  · intro l
    rw [seed,if_pos (by omega),prepare,if_pos l]
  intro r
  rw [seed,if_neg (by omega),source,if_neg (by omega),bank,endAt _ (by omega)]
  rfl

theorem high (m : Row) (u : Bool) : High (seed m u) m u := by
  intro j hj
  rw [seed,if_neg (by omega)]

private def pads : Nat → Nat
  | 0 => 0
  | k+1 => join 1 48 pad (pads k)

private def base := seed blank false

private theorem repeated (k n : Nat) : Has base (-1541-48*↑(k+n)) (48*n) (pads n) := by
  induction n with
  | zero => intro i hi;omega
  | succ n ih =>
    have h : Has base (-1541-48*↑(k+(n+1))) 48 pad := by
      intro i hi
      rw [base,seed,if_pos (by omega),prepare,if_pos (by omega),left,
        show (((-1541:Int)-48*↑(k+(n+1))+↑i+1541)%48).toNat=i by omega]
    rw [pads,show 48*(n+1)=48+48*n by omega]
    apply h.append
    rw [show (-1541:Int)-48*↑(k+(n+1))+↑(48:Nat)= -1541-48*↑(k+n) by omega]
    exact ih

private theorem near : Has base (-2213) 2957
    (join 1 2213 (join 1 672 (pads 14) patch) (pair false false false)) := by
  have a : Has base (-1541) 1541 patch := by
    intro i hi
    rw [base,seed,if_pos (by omega),prepare,if_neg (by omega),
      show ((-1541:Int)+↑i+1541).toNat=i by omega]
  exact ((repeated 0 14).append a).append (high blank false).pair

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem checks :
    agree 48 (evolve (pads 15) 322) 0=true ∧
    agree 2213 (evolve (join 1 2213 (join 1 672 (pads 14) patch)
      (pair false false false)) 322) 0=true := by
  decide +kernel

private theorem empty (j : Int) (hj : j<0) : frame base 322 j=false := by
  by_cases h : -2213≤j
  · have w := ((near.after 322 (m:=2213) (by decide)).replace
      (Nat.le_refl _) checks.2) (j+2213).toNat (by omega)
    rw [show (-2213:Int)+↑(322:Nat)+↑(j+2213).toNat=j+↑(322:Nat) by omega,
      Nat.zero_testBit] at w
    exact w.symm
  let k := (-2214-j).toNat/48
  let i := j-(-1541-48*↑(k+15))
  have a : 0≤i ∧ i<48 := by unfold i k;omega
  have w := (((repeated k 15).after 322 (m:=48) (by decide)).replace
    (Nat.le_refl _) checks.1) i.toNat (by omega)
  rw [show (-1541:Int)-48*↑(k+15)+↑(322:Nat)+↑i.toNat=j+↑(322:Nat) by unfold i at *;omega,
    Nat.zero_testBit] at w
  exact w.symm

theorem clear (m : Row) (u : Bool) (j : Int) (hj : j<0) :
    frame (seed m u) 322 j=false := by
  have low : ∀ j<0,seed m u j=base j := by
    intro i hi
    rw [base,seed,seed,if_pos hi,if_pos hi]
  exact (protect (high m u) (high blank false) low (Nat.le_refl _) _ hj).trans (empty _ hj)

variable {m x : Row} {u : Bool} {j : Int}

/-- Every site strictly above the target has the standard preparation. -/
def Aligned (x : Row) (m : Row) (u : Bool) (j : Int) :=
  ∀ i>j, x i=seed m u i

theorem Aligned.high (h : Aligned x m u j) (hj : j<0) : High x m u := by
  intro i hi
  exact (h i (by omega)).trans (Hidden.high _ _ i hi)

theorem Aligned.same (h : Aligned x m u j) (t : Nat) (i : Int) (hi : j<i) :
    frame x t i=frame (seed m u) t i :=
  Ruler.same (a:=j+1) (fun l hl => h _ (by omega)) t _ (by omega)

theorem Aligned.load (h : Aligned x m u j) (hj : j<0) :
    frame x 322 j=(x j ^^ prepare j) := by
  have base : seed m u j=prepare j := by rw [seed,if_pos hj]
  by_cases b : x j=prepare j
  · have eq : ∀ i≥j, x i=seed m u i := by
      intro i hi
      by_cases e : i=j
      · rw [e,b,base]
      exact h i (by omega)
    rw [Ruler.same eq _ _ (Int.le_refl _),clear _ _ _ hj,b]
    simp
  have diff : Rightmost x (seed m u) j := ⟨by rw [base];exact b,h⟩
  have ne := (front diff 322).1
  rw [clear _ _ _ hj] at ne
  cases hx : x j <;> cases hy : prepare j <;> simp_all

end Rule30.Quad.Hidden
