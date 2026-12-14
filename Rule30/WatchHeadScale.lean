import Rule30.WatchHeadRatesEquality

/-!
Locate the 736-tick port from above. Its last fourteen sites form a
word absent from all joins of two hidden records. The port is the
rightmost occurrence even when everything below it is arbitrary.
-/
namespace Rule30.HeadScale
open HeadRates (Bits Port shift)
open Quad.Hidden (bank code block)
open Plan.Packed (join)

def glyph (i : Nat) := (0x2dfde0 : Nat).testBit (12+i)

def flag (v : Row) : Row := fun z =>
  decide (∀ i : Fin 14, v (z-14+↑i.val)=glyph i.val)

set_option maxHeartbeats 4000000 in
private theorem inside :
    ∀ a b : Bool, ∀ d : Fin 372, ¬∀ i : Fin 14,
      (join 1 372 (code a) (code b)).testBit (d.val+i.val)=glyph i.val := by
  decide +kernel

private theorem across :
    ∀ a : Bool, ∀ d : Fin 13, ¬∀ i : Fin 14,
      let u := d.val+1+i.val
      (if u<14 then glyph u else (code a).testBit (u-14))=glyph i.val := by
  decide +kernel

variable {v m : Row} {b : Bits} {z : Int}

theorem tail (h : Port v m b) (i : Nat) (hi : i<14) :
    v (-14+↑i)=glyph i := by
  have t : ∀ x y q r s : Bool, ∀ j : Fin 14,
      (Bits.mk x y q r s).word.testBit (12+j.val)=glyph j.val := by decide +kernel
  rw [show -14+↑i=(-26:Int)+↑(12+i:Nat) by omega,←h.group (12+i) (by omega)]
  exact t b.x b.y b.q b.r b.s ⟨i,hi⟩

theorem hidden (m : Row) (k : Int) :
    ∃ i : Fin 14, bank m (k+↑i.val)≠glyph i.val := by
  let j := k/372
  let d : Fin 372 := ⟨(k%372).toNat,by omega⟩
  have eq : k=372*j+↑d.val := by change k=372*(k/372)+↑(k%372).toNat;omega
  have a := block m (j+1)
  rw [show 372*(j+1)=372*j+↑(372:Nat) by omega] at a
  have h := (block m j).append a
  obtain ⟨i,p⟩ := Classical.not_forall.mp (inside (m j) (m (j+1)) d)
  refine ⟨i,?_⟩
  rw [show k+↑i.val=372*j+↑(d.val+i.val:Nat) by omega,←h _ (by omega)]
  exact p

theorem latest (h : Port v m b) (k : Int) (hk : 0<k) :
    ∃ i : Fin 14, v (k-14+↑i.val)≠glyph i.val := by
  by_cases a : 14≤k
  · obtain ⟨i,g⟩ := hidden m (k-14)
    refine ⟨i,?_⟩
    rw [h.high _ (by omega)]
    exact g
  let d : Fin 13 := ⟨(k-1).toNat,by omega⟩
  have eq : k=↑d.val+1 := by change k=↑(k-1).toNat+1;omega
  obtain ⟨i,g⟩ := Classical.not_forall.mp (across (m 0) d)
  refine ⟨i,?_⟩
  dsimp only at g
  by_cases u : d.val+1+i.val<14
  · rw [if_pos u] at g
    rw [show k-14+↑i.val= -14+↑(d.val+1+i.val:Nat) by omega,tail h _ u]
    exact g
  rw [if_neg u] at g
  rw [h.high _ (by omega),
    show k-14+↑i.val=372*0+↑(d.val+1+i.val-14:Nat) by omega,
    ←block m 0 _ (by omega)]
  exact g

theorem last (h : Port (shift v z) m b) :
    flag v z=true ∧ ∀ i>z, flag v i=false := by
  constructor
  · rw [flag,decide_eq_true_iff]
    intro i
    rw [show z-14+↑i.val= -14+↑i.val+z by omega]
    exact tail h _ i.isLt
  intro k hk
  rw [flag,decide_eq_false_iff_not]
  obtain ⟨i,g⟩ := latest h (k-z) (by omega)
  intro eq
  apply g
  rw [shift,show k-z-14+↑i.val+z=k-14+↑i.val by omega,eq]

end Rule30.HeadScale
