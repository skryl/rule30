import Rule30.DoublePulsePrefix

/-!
The wider controller uses two further rays and an extra sixteen
ticks before the pulse program. The first field has just five blank
ticks on its older side. These suffice for both detectors even with
no restriction on the earlier controller.
-/
namespace Rule30.Double.Wide

def bits (m : Mask.Table) (d : Nat) :=
  if d<16 then false else Pulse.bits m (d-16)

def «prefix» (m : Mask.Table) (x : Nat) := Pulse.write x (bits m) 0 142

theorem prefix_top (m : Mask.Table) (x : Nat) :
    Wide.prefix m x >>> 142=power 142 x :=
  Eq.symm (Pulse.write_span _ _ _ _)

private theorem prefix_word (m : Mask.Table) (x : Nat) {d q : Nat}
    (lt : d<142) (h : power d q=Wide.prefix m x >>> d) :
    q=Pulse.path x 142 (bits m) d :=
  power_inj (h.trans (Eq.symm (Pulse.path_span _ _ _ (Nat.le_of_lt lt))))

theorem prefix_bit (m : Mask.Table) (x : Nat) {d q : Nat}
    (lt : d<142) (h : power d q=Wide.prefix m x >>> d) :
    q.testBit 0=bits m d := by
  rw [prefix_word m x lt h,Pulse.path_bit lt]

theorem bits_field (m : Mask.Table) (i : Fin 16) : bits m (16+8*i.val)=m i := by
  rw [bits,if_neg (by omega),show 16+8*i.val-16=8*i.val by omega,Pulse.bits_field]

theorem bits_blank (m : Mask.Table) {d : Nat} (h : d%8≠0) : bits m d=false := by
  unfold bits
  split
  · rfl
  exact Pulse.bits_blank m (by omega)

theorem prefix_quiet (m : Mask.Table) (x : Nat) {d q : Nat}
    (lt : d<142) (h : power d q=Wide.prefix m x >>> d) :
    q%512≠167 := by
  by_cases field : d%8=0
  · rw [prefix_word m x lt h]
    apply Pulse.after_blanks (by omega)
    intro i hi
    exact bits_blank m (by omega)
  have e := prefix_bit m x lt h
  rw [bits_blank m field,Nat.testBit_zero,decide_eq_false_iff_not] at e
  omega

/-- At least one of taps three and four is high in every report. -/
theorem prefix_decode (m : Mask.Table) {d : Nat} {a : Nat → Bool}
    (lt : d<142) (h : ∀ i, d+i<142 → a i=bits m (d+i)) :
    Pulse.decode a=0 := by
  by_cases field : d%8=0
  · apply Classical.byContradiction
    intro nz
    obtain ⟨v,n,read⟩ := Pulse.from_positive nz
    have yes : ∀ t : Fin 4, t.val≠0 → Pulse.slot t 3=true ∨ Pulse.slot t 4=true := by decide
    have no (i : Nat) (l : 3≤i) (u : i≤4) : Pulse.slot v i=false := by
      rw [← read i (by omega),h _ (by omega),bits_blank _ (by omega)]
    have p := yes v n
    rw [no 3 (by decide) (by decide),no 4 (by decide) (by decide)] at p
    simp at p
  exact Pulse.decode_dark ((h 0 (by omega)).trans (bits_blank m (by omega)))

end Rule30.Double.Wide
