import Rule30.QuickStopCadenceEdgeRank

/-! Reindex by the clock's eastern boundary, then force a low sample in each long quiet interval. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Edge

def shift (x : Row) : Row := fun i => x (20+i)

theorem apply_shift (x : Row) (t : Nat) (i : Int) :
    run (shift x) t i=run x t (20+i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,step,step,ih,ih,ih]
    congr 2 <;> omega

theorem shifted (x : Row) (t : Nat) :
    sig (run (shift x) t)=operand (run x t) := by
  apply Fresh.equal_bits (n:=7) (Nat.mod_lt _ (by decide)) (Fresh.operand_lt _)
  intro i e
  rw [←Agree.truncate _ _ _ e,
    low_bit _ (by omega),apply_shift,Port.bit _ e]
  congr 1
  omega

variable {x : Row} {k s : Nat}

theorem drive (a : Primed x) (p : ∀i≤k+s,issued x i=false) :
    line (shift (run x (11*k))) (11*s) := by
  intro t h
  have w := Lead.through a (k:=k+s) (fun i q => p _ (by omega))
    (t:=11*k+t) (by unfold Lead.date;omega)
  rw [run_add,Lead.rhythm,show (11*k+t)%11=t%11 by omega] at w
  rw [apply_shift]
  exact congrArg Prod.snd w

theorem cold (a : Primed x) (p : ∀i≤k,issued x i=false) (l : 3≤k) :
    Map.Wave.cold (operand (run x (11*k)))=true := by
  have g := Map.Wave.classify a (k:=k) (fun i q => p _ (by omega)) l
  have c := p k (by omega)
  simp [issued] at c
  rcases g with g|g
  · exact g.1
  have d := g.2.1
  omega

theorem falling (a : Primed x) (p : ∀i≤k+90,issued x i=false) (l : 3≤k) :
    ∃j,j≤90 ∧ run x (11*(k+j)) 21=false := by
  apply Classical.byContradiction
  intro y
  have hi : High (shift (run x (11*k))) (11*90) := by
    refine ⟨drive a p,?_⟩
    intro t e f
    have t0 : 11*k+t=11*(k+t/11) := by omega
    rw [shifted,←run_add,t0,ready,Bool.and_eq_true,Port.bit _ (by decide)]
    refine ⟨cold a (fun i q => p _ (by omega)) (by omega), ?_⟩
    cases g : run x (11*(k+t/11)) (21+↑(0:Nat))
    · exact False.elim (y ⟨t/11, by omega,g⟩)
    rfl
  have w := short hi
  omega

end Rule30.Quick.Stop.Free.Port.Cadence.Edge
