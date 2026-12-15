import Rule30.QuickStopCadenceMemoryResult

/-! After latching, every block of 45 samples contains a disagreement eleven ticks apart, regardless of later commands. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Memory

variable {p : Program} {x : Row} {b : Bool} {n t : Nat}

private theorem avoid {j : Nat} (l : j<16)
    (h : ∀ i<35,history p x (11*n+i) 2=(0x7af:Nat).testBit (i%11))
    (e : ∀ i<35,history p x (11*n+i) 3=Filter.pattern j (i%11)) : False := by
  have reached (i : Nat) (g : i≤35) :
      (Filter.stages i).permits (history p x (11*n+i)) j := by
    induction i with
    | zero =>
      let y := history p x (11*n+0)
      obtain ⟨r,u,v⟩ := Filter.first ⟨Filter.sample y 9,Filter.short y 9⟩
      refine ⟨⟨_,r⟩,u,?_⟩
      change ((Filter.stages 0).mask (Filter.sample y 9)).testBit j=true
      rw [v,show 65535=2^16-1 by decide,Nat.testBit_two_pow_sub_one]
      simp [l]
    | succ i ih =>
      obtain ⟨k,q,r⟩ := Filter.Table.advance (Filter.valid ⟨i,g⟩)
        (ih (by omega)) l (Nat.mod_lt _ (by decide)) (h i g) (e i g)
      refine ⟨k,Eq.trans ?_ q,r⟩
      rw [←Nat.add_assoc,Filter.sample,Filter.sample]
      congr 2
      funext a
      exact stepAt _ _ _ _ (by omega)
  obtain ⟨i,_⟩ := reached 35 (by omega)
  exact Fin.elim0 i

private theorem gap (a : Armed (frame p x n)) (d : hit (frame p x n)=true)
    {m : Nat} (l : n+3≤m) :
    ∃ i,i<24 ∧ history p x (11*m+i) 3≠history p x (11*m+i+11) 3 := by
  have v (i : Nat) : history p x (11*m+i) 2=(0x7af:Nat).testBit (i%11) ∧
      (i%11≠1 ∧ i%11≠3 ∧ i%11≠8 ∧ i%11≠10 →
        history p x (11*m+i) 3=(0x20:Nat).testBit (i%11)) := by
    rw [history]
    have y := (latched a d (j:=(11*m+i)/11) (by omega)).read ((11*m+i)%11)
    rw [Nat.mod_mod,show (11*m+i)%11=i%11 by omega] at y
    rw [show (11*m+i)%11=i%11 by omega]
    exact y
  let f := fun i => history p x (11*m+i) 3
  let j := (f 1).toNat+2*(f 3).toNat+4*(f 8).toNat+8*(f 10).toNat
  have z : j<16 ∧ j.testBit 0=f 1 ∧ j.testBit 1=f 3 ∧ j.testBit 2=f 8 ∧ j.testBit 3=f 10 := by
    unfold j
    generalize f 1=r;generalize f 3=s;generalize f 8=u;generalize f 10=g
    cases r <;> cases s <;> cases u <;> cases g <;> decide
  have spec (i : Nat) (u : i<11) : f i=Filter.pattern j i := by
    by_cases r : i=1
    · subst i;exact z.2.1.symm
    by_cases r : i=3
    · subst i;exact z.2.2.1.symm
    by_cases r : i=8
    · subst i;exact z.2.2.2.1.symm
    by_cases r : i=10
    · subst i;exact z.2.2.2.2.symm
    have g := (v i).2
    rw [Nat.mod_eq_of_lt u] at g
    unfold f
    rw [g (by omega),Filter.pattern]
    all_goals omega
  apply Classical.byContradiction
  intro q
  apply avoid z.1 (fun i _ => (v i).1)
  have same (i : Nat) (u : i<35) : f i=f (i%11) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases g : i<11
      · rw [Nat.mod_eq_of_lt g]
      have h : f (i-11)=f i := by
        apply Classical.byContradiction
        intro r
        apply q ⟨i-11,by omega,?_⟩
        rw [show 11*m+(i-11)+11=11*m+i by omega]
        exact r
      rw [←h,ih _ (by omega) (by omega),show (i-11)%11=i%11 by omega]
  exact fun i u => (same i u).trans (spec _ (by omega))

theorem permanent (a : Loop x b) (u : trips p b n) (l : 11*n+66≤t) :
    ∃ i,i<34 ∧ history p x (t+i) 3≠history p x (t+i+11) 3 := by
  obtain ⟨v,d⟩ := launch a u
  obtain ⟨y,z⟩ := fire v d
  let m := (t+10)/11
  obtain ⟨i,w,k⟩ := gap y z (m:=m) (by unfold m;omega)
  refine ⟨11*m+i-t,by unfold m;omega,?_⟩
  rw [Nat.add_sub_of_le (by unfold m;omega)]
  exact k

end Rule30.Quick.Stop.Free.Port.Cadence.Memory
