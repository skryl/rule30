import Rule30.DoublePulseSeam
import Rule30.DoublePortMaskCode

/-!
Store any 16-bit mask in 128 ticks at the same station. Each field
has seven blank samples before its data bit, so neither the spatial
marker nor the time code can occur. The first field works for every
earlier controller trace.
-/
namespace Rule30.Double.Pulse

def bits (m : Mask.Table) (j : Nat) :=
  if h : j/8<16 then decide (j%8=0) && m ⟨j/8,h⟩ else false

def «prefix» (m : Mask.Table) (x : Nat) := write x (bits m) 0 128

theorem prefix_top (m : Mask.Table) (x : Nat) :
    Pulse.prefix m x >>> 128=power 128 x :=
  Eq.symm (write_span _ _ _ _)

private theorem prefix_word (m : Mask.Table) (x : Nat) {d q : Nat}
    (lt : d<128) (h : power d q=Pulse.prefix m x >>> d) :
    q=path x 128 (bits m) d :=
  power_inj (h.trans (Eq.symm (path_span _ _ _ (Nat.le_of_lt lt))))

theorem prefix_bit (m : Mask.Table) (x : Nat) {d q : Nat}
    (lt : d<128) (h : power d q=Pulse.prefix m x >>> d) :
    q.testBit 0=bits m d := by
  rw [prefix_word m x lt h,path_bit lt]

theorem bits_field (m : Mask.Table) (i : Fin 16) : bits m (8*i.val)=m i := by
  simp only [bits,show 8*i.val/8=i.val by omega,show 8*i.val%8=0 by omega,dif_pos i.isLt]
  simp

theorem bits_blank (m : Mask.Table) {d : Nat} (h : d%8≠0) : bits m d=false := by
  unfold bits
  split <;> simp [h]

theorem prefix_quiet (m : Mask.Table) (x : Nat) {d q : Nat}
    (lt : d<128) (h : power d q=Pulse.prefix m x >>> d) :
    q%512≠167 := by
  by_cases field : d%8=0
  · rw [prefix_word m x lt h]
    apply after_blanks (by omega)
    intro i hi
    exact bits_blank m (by omega)
  have e := prefix_bit m x lt h
  rw [bits_blank m field,Nat.testBit_zero,decide_eq_false_iff_not] at e
  omega

theorem prefix_decode (m : Mask.Table) {d : Nat} {a : Nat → Bool}
    (lt : d<128) (h : ∀ i, d+i<128 → a i=bits m (d+i)) :
    decode a=0 := by
  by_cases field : d%8=0
  · apply decode_sparse
    intro i hi _
    rw [h (i+1) (by omega),bits_blank m (by omega)]
  exact decode_dark ((h 0 (by omega)).trans (bits_blank m (by omega)))

end Rule30.Double.Pulse
