import Rule30.QuickLibraryTrain

/-! Encoding finite lists, with one extra copy of a fixed blank tile
in each direction repeated periodically outside the patch. -/
namespace Rule30.Quick.Seven.Library.Train
variable {α : Type}

def stream (blank : α) (w : List α) (i : Int) :=
  if i<0 then blank else w[i.toNat]?.getD blank

namespace Belt

def row (b : Belt α) (p : Int → α) : Row := fun i =>
  (b.tile (p (-(i / ↑b.width)))).testBit (i % ↑b.width).toNat

variable (b : Belt α)

theorem layout (p : Int → α) : b.Shows p (b.row p) 0 := by
  have w := b.enough
  intro i j h
  rw [row,show (0:Int)-↑b.width*i+↑j=↑j+↑b.width*(-i) by rw [Int.mul_neg];omega,
    Int.add_mul_ediv_left _ _ (by omega),Int.ediv_eq_zero_of_lt (by omega) (by omega),
    Int.zero_add,Int.neg_neg,Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by omega) (by omega),Int.toNat_ofNat]

theorem unique {p : Int → α} {z : Row} {s : Int} (h : b.Shows p z s) (i : Int) :
    z (i+s)=b.row p i := by
  let n := -(i / ↑b.width)
  let j := (i % ↑b.width).toNat
  have w := b.enough
  have m := Int.emod_nonneg i (show (↑b.width:Int)≠0 by omega)
  have y := h n j (by have := Int.emod_lt_of_pos i (show (0:Int)<↑b.width by omega);unfold j;omega)
  have e := Int.ediv_add_emod i b.width
  rw [show s-↑b.width*n+↑j=i+s by unfold n j;rw [Int.mul_neg];omega] at y
  exact y

theorem restored (p : Int → α) (k : Nat) (i : Int) :
    run (b.row p) (15*k) (i+↑(15*k:Nat))=b.row p i := by
  have h := (b.layout p).repeated k
  rw [Int.zero_add] at h
  exact b.unique h i

def empty (blank : α) := b.row (fun _ => blank)

theorem repeats (blank : α) (i k : Int) :
    b.empty blank (i+↑b.width*k)=b.empty blank i := by
  simp only [empty,row,Int.add_mul_emod_self_left]

def left (blank : α) : Period :=
  ⟨List.ofFn fun i : Fin b.width => b.empty blank (-1-↑i.val), by
    rw [List.length_ofFn];have := b.enough;omega⟩

def right (blank : α) : Period :=
  ⟨List.ofFn fun i : Fin b.width => b.empty blank ↑i.val, by
    rw [List.length_ofFn];have := b.enough;omega⟩

theorem left_read (blank : α) (j : Nat) : (b.left blank).read j=b.empty blank (-1-↑j) := by
  simp only [left,Period.read,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
  have a : (↑(j % b.width):Int)+↑b.width*↑(j/b.width:Nat)=↑j := by
    exact_mod_cast Nat.mod_add_div j b.width
  have q := b.repeats blank (-1-↑(j%b.width:Nat)) (-↑(j/b.width:Nat))
  rw [Int.mul_neg,show (-1:Int)-↑(j%b.width:Nat)+ -(↑b.width*↑(j/b.width:Nat))= -1-↑j by omega] at q
  exact q.symm

theorem right_read (blank : α) (j : Nat) : (b.right blank).read j=b.empty blank ↑j := by
  simp only [right,Period.read,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
  have a : (↑(j % b.width):Int)+↑b.width*↑(j/b.width:Nat)=↑j := by
    exact_mod_cast Nat.mod_add_div j b.width
  exact (show b.empty blank ↑j=b.empty blank ↑(j%b.width:Nat) from
    a ▸ b.repeats blank ↑(j%b.width:Nat) ↑(j/b.width:Nat)).symm

def start (w : List α) : Int := ↑b.width*(1-↑w.length)

def encoding (blank : α) (read : List Bool → List α) : Encoding where
  left := b.left blank
  right := b.right blank
  start v := b.start (read v)
  data v := let w := read v
            List.ofFn fun i : Fin (b.width*w.length) =>
              b.row (stream blank w) (b.start w+↑i.val)

theorem encoded (blank : α) (read : List Bool → List α) (v : List Bool) :
    (b.encoding blank read).row v=b.row (stream blank (read v)) := by
  let w := read v
  have m : (0:Int)<↑b.width := by have := b.enough;omega
  have f : b.start w+↑(b.width*w.length:Nat)=(↑b.width:Int) := by
    simp only [start,Int.mul_sub,Int.mul_one,Int.natCast_mul]
    omega
  funext i
  simp only [Encoding.row,encoding,List.length_ofFn]
  by_cases l : i<b.start w
  · have a : i/↑b.width<1-(↑w.length:Int) :=
      (Int.ediv_lt_iff_lt_mul m).mpr (by rw [Int.mul_comm];exact l)
    have e : stream blank w (-(i/↑b.width))=blank := by
      rw [stream,if_neg (by omega),List.getElem?_eq_none (by omega)]
      rfl
    rw [if_pos l,left_read,show (-1:Int)-↑(b.start w-i-1).toNat=i+↑b.width*(↑w.length-1) by
      rw [Int.mul_sub,Int.mul_one];unfold start at l ⊢;rw [Int.mul_sub,Int.mul_one] at *;omega,
      repeats]
    simp only [empty,row,show read v=w from rfl,e]
  rw [if_neg l]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show b.start (read v)+↑(i-b.start (read v)).toNat=i by unfold w at l;omega]
  next h =>
    have g : (↑b.width:Int)≤i := by unfold w at *;omega
    have a : 1≤i/↑b.width := (Int.le_ediv_iff_mul_le m).mpr (by simpa only [Int.one_mul])
    have e : stream blank w (-(i/↑b.width))=blank := by rw [stream,if_pos (by omega)]
    rw [right_read,show (↑((i-b.start (read v)).toNat-b.width*(read v).length : Nat):Int)=
      i+↑b.width*(-1) by rw [Int.mul_neg,Int.mul_one];unfold w at *;omega,repeats]
    simp only [empty,row,show read v=w from rfl,e]

end Belt
end Rule30.Quick.Seven.Library.Train
