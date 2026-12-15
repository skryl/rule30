import Rule30.DoubleShortCode

/-!
A six-tap match excludes the preamble, all silent parts of the
schedule, and every tick after the last report. Near the last
report, no shift of one through six ticks can agree. Later still,
the earliest two taps would require a pair of consecutive ones.
-/
namespace Rule30.Double.Pulse

private theorem six_bits {a : Nat → Bool} (h : six a=true) :
    a 0=true ∧ a 1=false ∧ a 3=true ∧ a 4=false ∧ a 6=true ∧ a 7=true := by
  simpa [six,and_assoc] using h

theorem six_prefix (m : Mask.Table) {d : Nat} {a : Nat → Bool}
    (lt : d<128) (h : ∀ i, d+i<128 → a i=bits m (d+i)) :
    six a=false := by
  apply Bool.eq_false_iff.mpr
  intro e
  obtain ⟨v,_,w,_⟩ := six_bits e
  by_cases field : d%8=0
  · rw [h 3 (by omega),bits_blank m (by omega)] at w
    contradiction
  rw [h 0 (by omega),bits_blank m (by omega)] at v
  contradiction

set_option maxHeartbeats 1000000 in
private theorem slot_six : ∀ t : Fin 4, ∀ i : Fin 56,
    six (fun k => slot t (i.val+k))=true → i.val=0 ∧ t.val=3 := by
  decide +kernel

theorem six_middle (n : Nat) (tag : Nat → Fin 4) {d : Nat} {a : Nat → Bool}
    (lt : d<80+64*n) (h : ∀ i, d+i<80+64*n → a i=sample n tag (d+i))
    (e : six a=true) : scheduled n tag d=3 := by
  have v := (six_bits e).1
  rw [h 0 (by omega),Nat.add_zero,sample] at v
  split at v
  · rename_i l
    have sm : d%64<56 := by
      by_cases b : d%64<56
      · exact b
      rw [slot_dark _ (by omega)] at v
      contradiction
    have same (i : Nat) (small : i<8) : a i=slot (tag (d/64)) (d%64+i) := by
      rw [h i (by omega),sample,show (d+i)/64=d/64 by omega,if_pos l,
        show (d+i)%64=d%64+i by omega]
    rw [six_eq same] at e
    obtain ⟨r,t⟩ := slot_six (tag (d/64)) ⟨d%64,sm⟩ e
    rw [scheduled,if_pos ⟨r,l⟩,t]
  contradiction

private def possible (v : Fin 4) (d i : Nat) (b : Bool) : Bool :=
  decide (i<d) || (slot v (i-d)==b)

private theorem no_overlap : ∀ v : Fin 4, ∀ d : Fin 7,
    v.val≠0 → 0<d.val →
    possible v d.val 0 true=true → possible v d.val 1 false=true →
    possible v d.val 3 true=true → possible v d.val 4 false=true →
    possible v d.val 6 true=true → possible v d.val 7 true=true → False := by
  decide +kernel

theorem six_after (w n : Nat) (tag : Nat → Fin 4) (X : Int → Bool)
    (hw : w%512=167) (nz : (tag 0).val≠0)
    (past : ∀ j : Nat, j<8 → X (-↑j)=sample n tag j)
    (later : ∀ j : Nat, X ↑j=run (seed w) j 0) (t : Int) (pos : 0<t) :
    six (fun i => X (t-i))=false := by
  apply Bool.eq_false_iff.mpr
  intro e
  obtain ⟨a,b,c,d,f,g⟩ := six_bits e
  by_cases short : t<7
  · have ok (i : Nat) (hi : i<8) {k : Bool} (x : X (t-i)=k) :
        possible (tag 0) t.toNat i k=true := by
      unfold possible
      by_cases l : i<t.toNat
      · simp [l]
      rw [show t-(i:Int)= -↑(i-t.toNat:Nat) by omega,past _ (by omega),sample,
        show (i-t.toNat)/64=0 by omega,if_pos (Nat.zero_le _),
        show (i-t.toNat)%64=i-t.toNat by omega] at x
      simp [x]
    exact no_overlap (tag 0) ⟨t.toNat,by omega⟩ nz (by change 0<t.toNat;omega)
      (ok 0 (by decide) a) (ok 1 (by decide) b) (ok 3 (by decide) c)
      (ok 4 (by decide) d) (ok 6 (by decide) f) (ok 7 (by decide) g)
  let j := (t-7).toNat
  rw [show t-↑(7:Nat)=↑j by unfold j;omega,later] at g
  rw [show t-↑(6:Nat)=↑(j+1:Nat) by unfold j;omega,later,isolated hw j g] at f
  contradiction

end Rule30.Double.Pulse
