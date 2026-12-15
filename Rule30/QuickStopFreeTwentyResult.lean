import Rule30.QuickStopFreeTwenty

/-! Once a five-cell trial succeeds, site 2 settles onto
a drive that excludes all returns to period eleven at
site 20. The single early-warning column is irreversible. -/
namespace Rule30.Quick.Stop.Free.Port.Lag20

variable {x : Row} {t k j : Nat}

private theorem early : ∀ q : Fin 33,15≤q.val → ∀ i : Fin (Free.layer true q.val).size,
    let a := Free.layer true q.val
    3≤a.width ∧ (a.get i.val).testBit 2=(0x7af:Nat).testBit (q.val%11) := by
  decide +kernel

theorem drive (a : Armed x) (b : hit x=true) (l : 15≤t) :
    run x t 2=(0x7af:Nat).testBit (t%11) := by
  by_cases m : t<33
  · have h := round a (t:=t) (by rw [b];exact Nat.le_of_lt m)
    rw [b] at h
    obtain ⟨i,v⟩ := h.2
    obtain ⟨d,q⟩ := early ⟨t,m⟩ l i
    dsimp only at d q
    rw [←v,←Agree.truncate _ _ 2 d,low_bit _ (by decide)] at q
    exact q
  have y := ((a.latch b).read (t-33)).1
  rwa [←run_add,show 33+(t-33)=t by omega,show (t-33)%11=t%11 by omega] at y

theorem after (a : Armed x) (g : First (trial x) j) (n : Nat) :
    Drive (run x (11*j+15+11*n)) := by
  have v : ∀ i : Fin 11,(0x7af:Nat).testBit ((4+i.val)%11)=(0x7fa:Nat).testBit i.val := by
    decide +kernel
  intro d _
  have u := drive (a.visit g.2) g.1 (t:=15+11*n+d) (by omega)
  rw [←run_add,show 11*j+15+11*n+d=11*j+(15+11*n+d) by omega,run_add,u,
    show (15+11*n+d)%11=(4+d%11)%11 by omega]
  exact v ⟨_,by omega⟩

theorem downstream (a : Armed x) (g : First (trial x) j) (l : 11*j+15≤t) :
    ∃ d,d<47 ∧ run x (t+d) 20≠run x (t+d+11) 20 := by
  let n := (t-(11*j+15)+10)/11
  obtain ⟨i,b,v⟩ := mismatch (after a g n)
  have m : t≤11*j+15+11*n ∧ 11*j+15+11*n≤t+10 := by unfold n;omega
  rw [←run_add,←run_add] at v
  refine ⟨11*j+15+11*n+i-t,by omega,?_⟩
  rw [Nat.add_sub_of_le (by omega : t≤11*j+15+11*n+i),Nat.add_assoc _ i 11]
  exact v

def bound (d : Nat) := if d=2 then 69 else 77

theorem ahead (a : Primed x) (p : First (issued x) k) (l : Lead.date x k≤t) :
    ∃ d,d<bound (choice x k) ∧ run x (t+d) 20≠run x (t+d+11) 20 := by
  let y := 11*(k+choice x k)+15
  by_cases q : y≤t
  · obtain ⟨i,b,v⟩ := downstream a.armed (a.first p) q
    exact ⟨_,by unfold bound;split <;> omega,v⟩
  obtain ⟨i,b,v⟩ := mismatch (after a.armed (a.first p) 0)
  have h := Lead.timing a p
  have m : y-t≤bound (choice x k)-37 := by
    unfold y bound
    split <;> omega
  rw [←run_add,←run_add,Nat.mul_zero,Nat.add_zero] at v
  refine ⟨y+i-t,?_,?_⟩
  · have z : 37≤bound (choice x k) := by unfold bound;split <;> decide
    omega
  rw [Nat.add_sub_of_le (by omega : t≤y+i),Nat.add_assoc _ i 11]
  exact v

def recurs (x : Row) := ∃ t,∀ u,t≤u → run x u 20=run x (u+11) 20

theorem equivalent (a : Primed x) :
    (¬recurs x ↔ ∃ t,Lead.signal x t=true) ∧ (recurs x ↔ recovers x) := by
  by_cases b : ∃ k,issued x k=true
  · obtain ⟨k,p⟩ := earliest b
    have n : ¬recurs x := by
      rintro ⟨t,h⟩
      obtain ⟨d,_,w⟩ := ahead a p (t:=t+Lead.date x k) (by omega)
      exact w (h _ (by omega))
    exact ⟨iff_of_true n ⟨_,(Lead.word a p).1.1⟩,iff_of_false n (a.exact.1.mpr b)⟩
  have w := Lead.quiet a (fun i => Bool.eq_false_iff.mpr (fun h => b ⟨i,h⟩))
  have r : recurs x := by
    have y (j : Nat) : run x j 20=(Lead.rhythm j).2 := congrArg Prod.snd (w j).1
    refine ⟨0,fun j _ => ?_⟩
    rw [y,y,Lead.rhythm,Lead.rhythm,show (j+11)%11=j%11 by omega]
  have e : ¬∃ t,Lead.signal x t=true := by
    rintro ⟨t,h⟩
    exact Bool.false_ne_true ((w t).2.symm.trans h)
  exact ⟨iff_of_false (fun h => h r) e,iff_of_true r (Classical.byContradiction
    (fun h => b (a.exact.1.mp h)))⟩

end Rule30.Quick.Stop.Free.Port.Lag20
