import Rule30.QuickStopCadenceEdgeRise

/-! A bound on each adjacent pair independent of whether and when the first issue occurs. The constants include three warmup trials. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Edge

open Lead

variable {x : Row} {k t : Nat}

private theorem quiet_phase (a : Primed x)
    (p : ∀i≤k+90,issued x i=false) (l : 3≤k) (u : t≤11*k) (v : 11*k≤t+33) :
    ∃ d,d<1018 ∧ differs x 20 11 (t+d) := by
  obtain ⟨j,r,q⟩ := variation a p l
  refine ⟨11*(k+j)-t,by omega,?_⟩
  rw [Nat.add_sub_of_le (by omega : t≤11*(k+j))]
  exact fun h => q (congrArg Prod.snd h)

private theorem other_phase (a : Primed x)
    (p : First (issued x) k) (u : 11*k≤t+1023) :
    ∃ d,d<1018 ∧ differs x 20 11 (t+d) := by
  by_cases h : t+11≤date x k
  · have q := timing a p
    have r := through a p.2 (t:=date x k-11) (by omega)
    have s := breakAt a p
    have v : run x (date x k-11) 20=(rhythm (date x k-11)).2 := congrArg Prod.snd r
    have w : run x (date x k) 20=(!(rhythm (date x k)).2) := congrArg Prod.snd s
    rw [rhythm,show (date x k-11)%11=date x k%11 by omega] at v
    refine ⟨date x k-11-t,by omega,?_⟩
    rw [Nat.add_sub_of_le (by omega : t≤date x k-11)]
    intro e
    have y : run x (date x k-11) 20=run x (date x k-11+11) 20 := congrArg Prod.fst e
    rw [Nat.sub_add_cancel (by omega),v,w,rhythm] at y
    simp at y
  let b := max t (date x k)
  obtain ⟨j,r,g⟩ := gap a p (t:=b) (by unfold b;omega)
  obtain ⟨m,e,w⟩ := propagate g 1
  have l : t≤b ∧ b≤t+10 := by unfold b;omega
  refine ⟨b-t+j+m,by omega,?_⟩
  rw [←Nat.add_assoc,←Nat.add_assoc,Nat.add_sub_of_le l.1]
  exact w

theorem bound (a : Primed x) (n t : Nat) :
    ∃ d,d<1018+n ∧ differs x (20+↑n) 11 (t+d) := by
  let k := max 3 ((t+10)/11)
  have v : 3≤k ∧ t≤11*k ∧ 11*k≤t+33 := by unfold k;omega
  have q : ∃ d,d<1018 ∧ differs x 20 11 (t+d) := by
    by_cases g : ∃ i,i≤k+90 ∧ issued x i=true
    · obtain ⟨i,u,b⟩ := g
      obtain ⟨j,e⟩ := earliest (p:=issued x) ⟨i,b⟩
      have z : j≤i := Nat.le_of_not_lt (fun l => Bool.false_ne_true ((e.2 _ l).symm.trans b))
      exact other_phase a e (by omega)
    apply quiet_phase a _ v.1 v.2.1 v.2.2
    intro i l
    exact Bool.eq_false_iff.mpr (fun y => g ⟨i,l,y⟩)
  obtain ⟨d,r,y⟩ := q
  obtain ⟨j,u,w⟩ := propagate y n
  exact ⟨d+j,by omega,by rw [←Nat.add_assoc]; exact w⟩

end Rule30.Quick.Stop.Free.Port.Cadence.Edge
