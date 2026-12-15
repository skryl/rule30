import Rule30.ForwardLoomMemoryMask

/-! Thirty terminal ticks of the incoming wave. These narrower masks
force the actual write into the register before its decisive test. -/
namespace Rule30.ForwardLoom.Memory
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short)


variable {x : Row} {t : Nat}

def Narrow (x : Row) (t : Nat) := Band x (center (site 13) t) (phase t) 5 (focus t)

private theorem beginAt (h : Wave x (site 22) 234) : Narrow x 0 := by
  have c : center (site 22) 234=center (site 13) 0 := by decide +kernel
  have q : flight (234%26)=focus 0 := by decide +kernel
  have v : phase 234%143=phase 0%143 := by decide +kernel
  unfold Wave at h
  rw [c,q] at h
  exact Band.phase h v

private theorem next (h : Narrow x t) (b : t<30) : Narrow (step x) (t+1) := by
  have f := Band.next h (accepted ⟨t,b⟩)
  dsimp only at f
  rw [show center (site 13) t-back (decide (t%2=1))=center (site 13) (t+1) by
    unfold center back;split <;> simp_all only [decide_eq_true_eq] <;> omega] at f
  apply f.phase
  unfold phase back
  split <;> simp_all only [decide_eq_true_eq] <;> omega

private theorem after (h : Narrow x 0) (b : t≤30) :
    Narrow (run x t) t := by
  induction t with
  | zero => exact h
  | succ t ih => exact next (ih (by omega)) (by omega)

theorem path (h : Wave x (site 22) 0) (b : t≤30) :
    Narrow (run x (234+t)) t := by
  rw [run_add]
  exact after (beginAt (h.run 234)) b

theorem preparing (h : Narrow x 29) :
    x 163=false ∧ x 164=false ∧ x 165=true := by
  have p : ∀ i : Fin 32,(focus 29).testBit i.val=true →
      i.val.testBit 0=false ∧ i.val.testBit 1=true := by decide +kernel
  have z := p ⟨word x 164 5,short ..⟩ h.2
  dsimp only at z
  rw [word_bit _ _ (by decide),word_bit _ _ (by decide)] at z
  refine ⟨?_,z⟩
  rw [h.1 _ (by decide)]
  decide

theorem written (h : Narrow x 30) : Loaded x 11 true := by
  have p : ∀ i : Fin 32,(focus 30).testBit i.val=true →
      i.val.testBit 0=false ∧ i.val.testBit 1=true ∧ i.val.testBit 2=true :=
    by decide +kernel
  have z := p ⟨word x 163 5,short ..⟩ h.2
  dsimp only at z
  rw [word_bit _ _ (by decide),word_bit _ _ (by decide),word_bit _ _ (by decide)] at z
  change x 163=false ∧ x 164=true ∧ x 165=true at z
  have u (i : Int) (hi : i<163) : x i=bit (47+(i-site 11)) := by
    rw [h.1 i (by change i<163;omega)]
    apply same
    dsimp [phase,center,site]
    omega
  constructor
  · exact fun i hi => u _ (by dsimp [site] at hi;omega)
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases b : i<14
  · rw [word_bit _ _ b]
    by_cases c : i<11
    · rw [u _ (by dsimp [site];omega),
        show 47+(site 11+↑i-site 11)=47+↑i by omega]
      have f : ∀ j : Fin 11, bit (47+↑j.val)=(value true).testBit j.val := by decide
      exact f ⟨i,c⟩
    rcases show i=11 ∨ i=12 ∨ i=13 by omega with rfl|rfl|rfl
    · exact z.1
    · exact z.2.1
    exact z.2.2
  have e := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 14≤i by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) e),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : value true<2^14) e)]

end Rule30.ForwardLoom.Memory
