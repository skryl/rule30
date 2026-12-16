import Rule30.DoubleRelayBobbinWeavePulse

/-! Aperiodic choice of the leading writer and arbitrary finite
traces of that choice on a single fixed eight-phase source table.
All physical samples here still use the moving Queue reader. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.Prefix.Pulse
open HiddenTile.Ivy.Fifo (Word)
open QueueRun (Bit time)
set_option Elab.async false

def Seen (w : Word) (k : Nat) (p : Bool) :=
  ∃i j r s,
    let t := marker w k
    let a := time machine (true::w) (k+1)
    Bit machine (true::w) (t+3) (!p) i ∧ Bit machine (true::w) (t+47) p j ∧
    Bit machine (true::w) a false r ∧ Bit machine (true::w) (a+1) true s ∧
    i<j ∧ j<r ∧ r<s

theorem genuine (w : Word) (k : Nat) : Seen w k (control false (true::w) k) := by
  obtain ⟨x,y,_,p,q⟩ := produced w k
  obtain ⟨i,u⟩ := QueueRun.witness x
  obtain ⟨j,v⟩ := QueueRun.witness y
  obtain ⟨r,a⟩ := QueueRun.witness p
  obtain ⟨s,b⟩ := QueueRun.witness q
  exact ⟨i,j,r,s,u,v,a,b,u.before v (by omega),v.before a (before_return w k),
    a.before b (Nat.lt_succ_self _)⟩

theorem exact_choice (w : Word) (k : Nat) (p : Bool) :
    Seen w k p ↔ p=control false (true::w) k := by
  constructor
  · rintro ⟨_,_,_,_,_,⟨j,v,_,h⟩,_⟩
    exact h.symm.trans ((produced w k).2.1.2 j v).1
  rintro rfl
  exact genuine w k

theorem arbitrary (w : Word) :
    ∃u : Word,u.length=w.length ∧ ∀i : Fin w.length,Seen u (i.val+1) w[i.val] := by
  obtain ⟨u,l,h⟩ := leading false w
  refine ⟨u,l,fun i => ?_⟩
  rw [exact_choice]
  have e := congrArg (fun s => s[i.val]?) h
  simpa [report,List.getElem?_ofFn,i.isLt,List.getElem?_eq_getElem] using e.symm

theorem changing (w : Word) (n d : Nat) (a : 0<d) :
    ∃j≥n,∃p,Seen w j p ∧ Seen w (j+d) (!p) := by
  obtain ⟨j,l,e⟩ := aperiodic false (true::w) (by simp) n d a
  exact ⟨j,l,_,genuine w j,(exact_choice _ _ _).mpr (Bool.eq_not_of_ne (Ne.symm e)).symm⟩

end Rule30.DoubleRelay.Bobbin.Weave.Prefix.Pulse
