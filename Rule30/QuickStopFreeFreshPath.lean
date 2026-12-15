import Rule30.QuickStopFreeFreshRoute

/-! An honest sequence of missed trials with a constant site 26
sample would leave a surviving lane in the corresponding mask. -/
namespace Rule30.Quick.Stop.Free.Port.Fresh

variable {x : Row} {b : Bool} {s t k : Nat}

private theorem init_bit (a : Admitted b 0 (operand x)) :
    (init b).testBit (lane b 0 x)=true := by
  rw [init,Nat.testBit_two_pow_sub_one]
  have l := Nat.mul_le_mul_left (2^span b) a.2.1
  rw [Nat.mul_succ] at l
  exact decide_eq_true (Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left (window_lt x 28 (span b)) _) l)

theorem walk_bit (g : ∀ r<11*s,run x r 20=(0x66f:Nat).testBit (r%11))
    (m : ∀ k≤s,Map.Wave.cold (operand (run x (11*k)))=true ∧ run x (11*k) 26=b) :
    (walk b (init b) (11*s)).testBit (lane b 0 x)=true := by
  have a := fun {t} (l : t≤11*s) => route g m l
  have v (r t : Nat) (h : t+r=11*s) :
      (walk b (init b) r).testBit (lane b (t%11) (run x t))=true := by
    induction r generalizing t with
    | zero =>
      have c := a (t:=t) (by omega)
      rw [walk,show t%11=0 by omega] at *
      exact init_bit c
    | succ r ih =>
      have y := a (t:=t+1) (by omega)
      have u := ih (t+1) (by omega)
      rw [run,show (t+1)%11=(t%11+1)%11 by omega] at y u
      rw [walk,show phase (r+1)=t%11 by unfold phase;omega]
      exact node_bit (a (by omega)) y (g _ (by omega)) u
  exact v _ 0 (by omega)

theorem from_row (a : Primed x) (l : 3≤k) (p : ∀ i≤k+s,issued x i=false)
    (u : ∀ j≤s,run x (11*(k+j)) 26=b) :
    (walk b (init b) (11*s)).testBit (lane b 0 (run x (11*k)))=true := by
  apply walk_bit
  · intro t h
    have w := Lead.through a (k:=k+s) (fun i q => p _ (by omega))
      (t:=11*k+t) (by unfold Lead.date;omega)
    rw [run_add,Lead.rhythm,show (11*k+t)%11=t%11 by omega] at w
    exact congrArg Prod.snd w
  intro j h
  rw [←run_add,←Nat.mul_add]
  have g := Map.Wave.classify a (k:=k+j) (fun i q => p _ (by omega)) (by omega)
  have c := p (k+j) (by omega)
  simp [issued] at c
  rcases g with g|g
  · exact ⟨g.1,u j h⟩
  have d := g.2.1
  omega

end Rule30.Quick.Stop.Free.Port.Fresh
