import Rule30.QuickStopCadenceEdgeOrbit

/-! A low cannot repeat on the next trial. Only twelve cells of the eastern continuation can affect this reading. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Edge

def north (z : Nat) : Nat → Nat
  | 0 => z
  | t+1 => Watched.tick ((0x66f:Nat).testBit t) (north z t)

private theorem forced : ∀ i : Fin 128,Map.Wave.cold i.val=true →
    i.val.testBit 0=false → ∀ h : Fin 32,
    (north (i.val+128*h.val) 11).testBit 0=true := by decide +kernel

variable {x : Row} {k : Nat}

private theorem cone {z : Nat} (w : Upper x 12 z) (p : line x 11) :
    run x 11 1=(north z 11).testBit 0 := by
  have go (t : Nat) (e : t≤11) : Upper (run x t) (12-t) (north z t) := by
    induction t with
    | zero => exact w
    | succ t ih =>
      have v := ih (by omega)
      rw [show 12-t=12-(t+1)+1 by omega] at v
      have h := v.step
      rw [p t e,Nat.mod_eq_of_lt e] at h
      exact h
  exact go 11 (by decide) 0 (by decide)

theorem rising (a : Primed x) (p : ∀i≤k+1,issued x i=false) (l : 3≤k)
    (m : run x (11*k) 21=false) : run x (11*(k+1)) 21=true := by
  obtain ⟨z,v,r⟩ := Upper.witness (shift (run x (11*k))) 12
  have s : operand (run x (11*k))=z%128 := by
    have d := shifted (run x (11*k)) 0
    rw [run,run] at d
    exact d.symm.trans (v.equal (d:=7) (by decide) (by decide))
  have c := cold a (k:=k) (fun i q => p _ (by omega)) l
  have f : (operand (run x (11*k))).testBit 0=false := by
    rw [Port.bit _ (by decide)];exact m
  rw [s] at c f
  have u := forced ⟨_,Nat.mod_lt _ (by decide)⟩ c f ⟨z/128,by omega⟩
  dsimp only at u
  rw [Nat.mod_add_div] at u
  have b := cone v (drive a p)
  rw [apply_shift,←run_add,←Nat.mul_succ] at b
  exact b.trans u

theorem variation (a : Primed x) (p : ∀i≤k+90,issued x i=false) (l : 3≤k) :
    ∃j,j<90 ∧ run x (11*(k+j)) 21≠run x (11*(k+j)+11) 21 := by
  apply Classical.byContradiction
  intro bad
  have constant (j : Nat) (h : j≤90) : run x (11*(k+j)) 21=run x (11*k) 21 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [←Nat.add_assoc,Nat.mul_succ,←ih (by omega)]
      apply Eq.symm
      exact Classical.byContradiction (fun q => bad ⟨j,by omega,q⟩)
  obtain ⟨j,d,v⟩ := falling a p l
  rw [constant j d] at v
  have w := rising a (fun i q => p _ (by omega)) l v
  rw [constant 1 (by decide),v] at w
  contradiction

end Rule30.Quick.Stop.Free.Port.Cadence.Edge
