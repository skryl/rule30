import Rule30.TrackFlagPocketReader

/-! Place the pending appendant cursors in consecutive intervals,
including the case of several consecutive empty rules. -/
namespace Rule30.TrackPairRead.Pocket
set_option Elab.async false
set_option maxHeartbeats 1600000

variable {p : CTS.Program}

def lengths (p : CTS.Program) := (List.ofFn p.rules).map List.length

def base (p : CTS.Program) (i : Nat) := ((lengths p).take i).sum

theorem appended (xs ys : List Nat) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

theorem after (p : CTS.Program) (j : Fin p.size) :
    base p (j.val+1)=base p j.val+(p.rules j).length := by
  have g : j.val<(lengths p).length := by simp [lengths]
  rw [base,List.take_succ_eq_append_getElem g,appended,base]
  simp [lengths]

theorem monotone (p : CTS.Program) {i j : Nat} (h : i≤j) : base p i≤base p j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    apply Nat.le_trans ih
    rw [base,base,List.take_succ,appended]
    exact Nat.le_add_right ..

theorem endBase (p : CTS.Program) : base p p.size=(lengths p).sum := by
  have l : (lengths p).length=p.size := by simp [lengths]
  exact congrArg List.sum (List.take_of_length_le (Nat.le_of_eq l))

def pointers (p : CTS.Program) := 1+p.size+(lengths p).sum

def number : Pointer p → Fin (pointers p)
  | .failed => ⟨0,by unfold pointers;omega⟩
  | .idle j => ⟨1+j.val,by unfold pointers;omega⟩
  | .reading j k =>
    ⟨1+p.size+base p j.val+k.val,by
      have g := monotone p (Nat.succ_le_of_lt j.isLt)
      rw [endBase,after] at g
      unfold pointers;omega⟩

theorem ordered {i j : Fin p.size} (u : Fin (p.rules i).length) (h : i.val<j.val) :
    base p i.val+u.val<base p j.val := by
  have g := monotone p (Nat.succ_le_of_lt h)
  rw [after] at g;omega

theorem distinguish {s t : Pointer p} (h : number s=number t) : s=t := by
  have x := congrArg Fin.val h
  cases s <;> cases t <;> simp only [number] at x
  all_goals first | rfl | omega | skip
  case idle.idle i j => exact congrArg Pointer.idle (Fin.ext (by omega))
  case reading.reading i u j v =>
    have y : i=j := by
      apply Fin.ext
      rcases Nat.lt_trichotomy i.val j.val with b|b|b
      · have := ordered u b;omega
      · exact b
      have := ordered v b;omega
    subst j
    exact congrArg (Pointer.reading i) (Fin.ext (by omega))

end Rule30.TrackPairRead.Pocket
