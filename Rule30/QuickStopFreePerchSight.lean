import Rule30.QuickStopFreePerch

/-! Only the last four physical sites of an operand are needed
after three misses. Each sighting ensures the next trial misses
as well. There is no assumption on the continuation of the row. -/
namespace Rule30.Quick.Stop.Free.Port.Perch

def stripe (x : Row) := x 24=true ∧ x 25=false ∧ x 26=true ∧ x 27=false

variable {x : Row} {k : Nat}

theorem stripe_of (h : operand x=42) : stripe x := by
  have f (j : Nat) (l : j<7) : x (21+↑j)=(42:Nat).testBit j := by rw [←bit x l,h]
  exact ⟨f 3 (by decide),f 4 (by decide),f 5 (by decide),f 6 (by decide)⟩

private theorem four : ∀ p : Fin 128,Map.Wave.cold p.val=true ∨ p.val=39 ∨ p.val=125 →
    p.val.testBit 3=true → p.val.testBit 4=false → p.val.testBit 5=true →
    p.val.testBit 6=false → p.val=42 := by decide +kernel

theorem read (a : Primed x) (u : 3≤k) (p : ∀ i<k,issued x i=false)
    (e : stripe (run x (11*k))) : operand (run x (11*k))=42 := by
  have h := Map.Wave.classify a p u
  apply four ⟨_,Fresh.operand_lt _⟩
  · exact h.imp (fun v => v.1) (fun v => v.1)
  · exact (bit _ (by decide)).trans e.1
  · exact (bit _ (by decide)).trans e.2.1
  · exact (bit _ (by decide)).trans e.2.2.1
  · exact (bit _ (by decide)).trans e.2.2.2

set_option maxHeartbeats 10000000
set_option maxRecDepth 6000

private theorem table : ∀ t : Fin 11, ∀ z : Fin 128,
    (forward (11+t.val)).testBit z.val=true → ∀ h : Fin 2,
    (forward (11+t.val+1)).testBit (Fresh.out t.val z.val h.val)=true := by
  decide +kernel

theorem two (a : Primed x) (h : operand x=42) : delay x=0 ∧ delay (run x 11)=0 := by
  have miss : delay x=0 := by rw [delay,h];decide
  have z (i : Nat) (l : i<1) : issued x i=false := by
    rw [show i=0 by omega]
    exact decide_eq_false (fun q => q miss)
  have w (t : Nat) (l : t≤11) : (forward (11+t)).testBit (operand (run x t))=true := by
    induction t with
    | zero => rw [run,h];decide
    | succ t ih =>
      have e : run x t 20=(0x66f:Nat).testBit t := by
        have g := Lead.through a z (t:=t) (by unfold Lead.date;omega)
        rw [Lead.rhythm,Nat.mod_eq_of_lt (by omega)] at g
        exact congrArg Prod.snd g
      rw [run,Fresh.out_row e (by decide : 0<15)]
      exact table ⟨t,l⟩ ⟨_,Fresh.operand_lt _⟩ (ih (by omega))
        ⟨_,Nat.mod_lt _ (by decide : 0<2)⟩
  have v : ∀ j : Fin 128,(forward 22).testBit j.val=true → choose j.val=0 := by
    decide +kernel
  exact ⟨miss,v ⟨_,Fresh.operand_lt _⟩ (w 11 (by decide))⟩

theorem all_four (a : Primed x) (u : 2≤k) (p : ∀ i<k+1,issued x i=false)
    (e : ∀ j<4,stripe (run x (11*(k+1+2*j)))) :
    (∀ i<k+7,issued x i=false) ∧ ∀ j<4,operand (run x (11*(k+1+2*j)))=42 := by
  have q (j : Nat) (h : j≤3) : ∀ i<k+1+2*j,issued x i=false := by
    induction j with
    | zero => exact p
    | succ j ih =>
      have y := ih (by omega)
      have v := two (a.visit y) (read a (by omega) y (e _ (by omega)))
      intro i l
      by_cases r : i<k+1+2*j
      · exact y i r
      rw [issued,choice]
      rcases (show i=k+1+2*j ∨ i=k+1+2*j+1 by omega) with rfl|rfl
      · rw [v.1];decide
      rw [Nat.mul_succ,run_add,v.2];decide
  exact ⟨q 3 (by decide),fun j h => read a (by omega) (q j (by omega)) (e j h)⟩

end Rule30.Quick.Stop.Free.Port.Perch
