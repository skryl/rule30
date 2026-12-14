import Rule30.CompassQueueExtend

/-!
Store the whole finite cyclic table of clearance counts as rows of
equal-width binary words, least significant bit first. Decoding needs
only the number of entries, the payload length, and the starting ray.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue
open Pulse (Word)
open CTS (Program)

def phase (p : Program) (j : Nat) : Fin p.size := ⟨j/3%p.size,Nat.mod_lt _ p.positive⟩

def widths (p : Program) := List.ofFn fun i : Fin p.size => (signals (p.rules i)).log2

def width (p : Program) := (widths p).foldr Nat.max 0+1

def data (p : Program) : Word :=
  List.ofFn fun z : Fin (width p*p.size) =>
    let i : Fin p.size := ⟨z.val/width p%p.size,Nat.mod_lt _ p.positive⟩
    (signals (p.rules i)).testBit (z.val%width p)

def fetch (size : Nat) (d : Word) (j : Nat) : Nat :=
  let w := d.length/size
  Watched.pack (List.ofFn fun i : Fin w => (d[w*(j/3%size)+i.val]?).getD false)

theorem maxBound {a : List Nat} {m : Nat} (h : m∈a) : m≤a.foldr Nat.max 0 := by
  induction a with
  | nil => contradiction
  | cons b a ih =>
    rw [List.foldr]
    rcases List.mem_cons.mp h with e|g
    · rw [e];exact Nat.le_max_left ..
    exact Nat.le_trans (ih g) (Nat.le_max_right ..)

theorem enough (p : Program) (i : Fin p.size) :
    (signals (p.rules i)).log2<width p := by
  apply Nat.lt_succ_of_le
  apply maxBound
  exact List.mem_ofFn.mpr ⟨i,rfl⟩

theorem length (p : Program) : (data p).length=width p*p.size := List.length_ofFn

theorem cell (p : Program) (i : Fin p.size) (r : Nat) (h : r<width p) :
    ((data p)[width p*i.val+r]?).getD false=(signals (p.rules i)).testBit r := by
  have z : width p*i.val+r<(data p).length := by
    rw [length]
    have a := Nat.mul_le_mul_left (width p) i.isLt
    rw [Nat.mul_succ] at a
    omega
  rw [List.getElem?_eq_getElem z]
  simp only [data,List.getElem_ofFn]
  dsimp only [Option.getD]
  have eq : (⟨(width p*i.val+r)/width p%p.size,Nat.mod_lt _ p.positive⟩ : Fin p.size)=i := by
    apply Fin.ext
    dsimp only
    rw [Nat.mul_add_div (by omega : 0<width p),Nat.div_eq_of_lt h,Nat.add_zero,
      Nat.mod_eq_of_lt i.isLt]
  rw [eq,Nat.mul_add_mod,Nat.mod_eq_of_lt h]

theorem retrieved (p : Program) (j : Nat) :
    fetch p.size (data p) j=signals (p.rules (phase p j)) := by
  rw [fetch,length,Nat.mul_div_cancel _ p.positive]
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Watched.pack_bit]
  by_cases h : r<width p
  · rw [List.getElem?_eq_getElem (by simpa using h),List.getElem_ofFn]
    exact cell p (phase p j) r h
  rw [List.getElem?_eq_none (by rw [List.length_ofFn];omega),Watched.short _ _ (by have := enough p (phase p j);omega)]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue
