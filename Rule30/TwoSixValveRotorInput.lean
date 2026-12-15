import Rule30.TwoSixValveRotorTape

/-!
A finite patch between blank tails. Only two literal sites set
the positive flags. The lower binary blocks represent the
remaining units and a terminator. Patch length is logarithmic.
-/
namespace Rule30.Two.Six.Valve.Rotor
open Packet (Has)

def body (x y w : Nat) : Nat → Nat
  | 0 => block false false
  | n+1 => if n<w then field x y n else if n=w then term else 0

def payload (x y w : Nat) : Row := fun j =>
  let d := (-1-j).toNat
  (body x y w (d/17)).testBit (16-d%17)

def build (x y w : Nat) := seed (positive x) (positive y) (payload x y w)
def row (x y : Nat) := build x y (width x y)

theorem page_at (x y w n : Nat) :
    Has (build x y w) (page n) 17 (body x y w n) := by
  intro i l
  have p : page n+i<0 := by unfold page;omega
  rw [build,seed,if_pos p,payload]
  rw [show (-1-(page n+i)).toNat/17=n by unfold page;omega,
    show 16-(-1-(page n+i)).toNat%17=i by unfold page;omega]

theorem installed (x y w : Nat) (h : max x y<2^w) :
    Installed (build x y w) x y w := by
  refine ⟨placed _ _ _,h,page_at x y w 0,?_,?_⟩
  · intro i e
    simpa only [loc,body,if_pos e] using page_at x y w (i+1)
  simpa only [loc,body,if_neg (Nat.lt_irrefl w),if_pos rfl] using page_at x y w (w+1)

theorem ready (x y : Nat) : Installed (row x y) x y (width x y) :=
  installed _ _ _ Nat.lt_log2_self

theorem left (x y w : Nat) {j : Int} (l : j < -(span w:Int)) : build x y w j=false := by
  have e : j<0 := by omega
  have b : w+2≤(-1-j).toNat/17 := by unfold span at l;omega
  obtain ⟨n,t⟩ := Nat.exists_eq_add_of_le b
  simp only [build,seed,if_pos e,payload,t,show w+2+n=(w+1+n)+1 by omega,body,
    if_neg (by omega : ¬w+1+n<w),if_neg (by omega : ¬w+1+n=w)]
  simp

theorem right (x y w : Nat) {j : Int} (l : 11≤j) : build x y w j=false := by
  rw [build,seed,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show code (positive x) (positive y)<2^11 from
      (show ∀ a b : Bool, code a b<2^11 by decide) _ _)
    (Nat.pow_le_pow_right (by decide) (by omega)))

def patch (x y : Nat) := List.ofFn fun j : Fin (span (width x y)+11) =>
  row x y (-(span (width x y):Int)+j.val)

def input (x y : Nat) := List.replicate x false++List.replicate y true
private def blank : Period := ⟨[false],by decide⟩

def encoder : Encoding where
  left := blank
  right := blank
  start w := -(span (width (w.count false) (w.count true)):Int)
  data w := patch (w.count false) (w.count true)

theorem counts (x y : Nat) :
    (input x y).count false=x ∧ (input x y).count true=y := by
  simp [input,List.count_replicate]

theorem size (x y : Nat) :
    (encoder.data (input x y)).length=17*((max x y).log2+3)+11 := by
  simp only [encoder,(counts x y).1,(counts x y).2,patch,List.length_ofFn,span,width]

theorem physical (x y : Nat) : encoder.row (input x y)=row x y := by
  have b (n : Nat) : blank.read n=false := by simp [blank,Period.read]
  funext j
  simp only [Encoding.row,encoder,(counts x y).1,(counts x y).2]
  split
  · rename_i l
    exact (b _).trans (left _ _ _ l).symm
  rename_i l
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn,(counts x y).1,(counts x y).2]
    rw [show -(span (width x y):Int)+↑(j - -(span (width x y):Int)).toNat=j by omega]
  rename_i e
  simp only [patch,List.length_ofFn] at e
  exact (b _).trans (right _ _ _ (by omega)).symm

end Rule30.Two.Six.Valve.Rotor
