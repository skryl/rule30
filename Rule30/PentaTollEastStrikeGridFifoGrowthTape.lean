import Rule30.PentaTollEastStrikeGridFifoGrowthLaw

/-! The recurrence on the complete binary queue, including every
generated symbol, with no quotient on the number of blocks. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Growth
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 650

variable {a : Table} {w : List Bool} {k : Nat}

theorem start (a : Table) (w : List Bool) : tape a w 0=w := by
  simp [tape,size,made,zero]

theorem pending (a : Table) (e : k≤w.length) :
    tape a w k=w.drop k++blocks (made a w k) := by
  rw [tape,size,if_pos (.inl e),Nat.sub_eq_zero_of_le e,Nat.sub_zero,blocks]

theorem before (a : Table) (e : k<w.length) :
    tape a w k=w[k]::(w.drop (k+1)++blocks (made a w k)) := by
  rw [pending a (Nat.le_of_lt e),List.drop_eq_getElem_cons e]
  rfl

theorem generated (a : Table) (l : w.length≤k) :
    tape a w k=strip (k-w.length) (size a w k) := by
  rw [tape,List.drop_eq_nil_of_le l,List.nil_append]

theorem live (a : Table) (e : Cyclic.flag w w.length=true) (l : w.length≤k) :
    0<size a w k := by
  rw [size,if_pos (.inr e)]
  have := (growing a w e l).2
  omega

theorem empty (a : Table) (w : List Bool) (k : Nat) :
    tape a w k=[] ↔ w.length≤k ∧ Cyclic.flag w w.length=false := by
  by_cases f : k<w.length
  · simp [before a f,show ¬w.length≤k by omega]
  have l : w.length≤k := by omega
  rw [generated a l]
  cases e : Cyclic.flag w w.length
  · have z : made a w w.length=0 := by
      have := seen a (Nat.le_refl w.length)
      rw [e] at this
      simp at this
      exact this
    have g : size a w k=0 := by
      by_cases b : k=w.length
      · rw [b,size,if_pos (.inl (Nat.le_refl _)),z]
        simp
      rw [size,if_neg (by simp [e];omega)]
    simp [g,zero,l]
  have h := live a e l
  rw [strip,List.ofFn_eq_nil_iff]
  simp [Nat.ne_of_gt h]

theorem status (a : Table) (w : List Bool) (k : Nat) :
    tape a w k=[] ↔ Cyclic.tape w k=[] := (empty a w k).trans (Cyclic.empty w k).symm

theorem onTape (g : tape a w k≠[]) (l : w.length≤k) : Cyclic.flag w w.length=true := by
  rw [Ne,empty] at g
  cases e : Cyclic.flag w w.length <;> simp [e,l] at g ⊢

theorem front (g : tape a w k≠[]) :
    (tape a w k).headD false=source w k := by
  by_cases d : k<w.length
  · rw [source,dif_pos d,before a d,List.headD_cons]
  have l : w.length≤k := by omega
  have z := live a (onTape g l) l
  rw [source,dif_neg d,generated a l,show size a w k=size a w k-1+1 by omega,pop,List.headD_cons]

theorem first (a : Table) (e : k<w.length) :
    CTS.next (config a k (tape a w k))=config a (k+1) (tape a w (k+1)) := by
  rw [before a e,tick,pending a (show k+1≤w.length by omega),made,source,dif_pos e,
    List.append_assoc,blocks,blocks,blocks,Nat.mul_add,combine _ _ _ (by omega),blocks]

theorem nextSize (a : Table) (e : Cyclic.flag w w.length=true) (l : w.length≤k) :
    size a w (k+1)=size a w k-1+7*emit a k (bit (k-w.length)) := by
  have := (growing a w e l).2
  rw [size,if_pos (.inr e),size,if_pos (.inr e),made,source,dif_neg (by omega)]
  omega

theorem aligned (a : Table) (e : Cyclic.flag w w.length=true) (l : w.length≤k) :
    (k-w.length+1+(size a w k-1))%7=0 := by
  have := (growing a w e l).2
  rw [size,if_pos (.inr e)]
  omega

theorem subsequent (a : Table) (e : Cyclic.flag w w.length=true) (l : w.length≤k) :
    CTS.next (config a k (tape a w k))=config a (k+1) (tape a w (k+1)) := by
  have h := live a e l
  have p : tape a w k=bit (k-w.length)::strip (k-w.length+1) (size a w k-1) := by
    rw [generated a l,←pop,Nat.sub_add_cancel h]
  rw [p,tick,generated a (show w.length≤k+1 by omega),nextSize a e l,
    show k+1-w.length=k-w.length+1 by omega,combine _ _ _ (aligned a e l)]

theorem advance (g : tape a w k≠[]) :
    CTS.next (config a k (tape a w k))=config a (k+1) (tape a w (k+1)) := by
  by_cases l : k<w.length
  · exact first a l
  exact subsequent a (onTape g (by omega)) (by omega)

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Growth
