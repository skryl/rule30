import Rule30.QuickStopTripletLimitReach

/-! A sharp physical limit and its consequences for larger cyclic tag queues.
No assumption is placed on any eastern cell beyond the six-cell entrance. -/
namespace Rule30.Quick.Stop.Free.Port.Triplet.Limit

variable {x : Row} {p : CTS.Program} {c : CTS.Config p}

def witness : Nat := 0x3fe44974e

theorem sharp : Armed (seedRow witness) ∧ Streak (seedRow witness) 6 := by
  have w : ∀ j : Fin 6,
      check (raw witness j)=true ∧
      (raw witness j).testBit 11=false ∧ (raw witness j).testBit 13=false := by
    decide +kernel
  refine ⟨(ready (w ⟨0,by decide⟩).1).1,?_⟩
  have r (j : Nat) (d : j<6) : run (seedRow witness) (11*j)=seedRow (raw witness j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Nat.mul_succ,run_add,ih (by omega),replay (w ⟨j,by omega⟩).1]
      rfl
  intro j d
  rw [r j d]
  obtain ⟨u,v,m⟩ := w ⟨j,d⟩
  exact ⟨(ready u).2, (east _ 14 11 (by decide)).trans v,
    (east _ 14 13 (by decide)).trans m⟩

/-- A necessary condition for any extension that preserves the two low
flags on queues of length at least three. All other data and checks are free. -/
def Fits (x : Row) (c : CTS.Config p) :=
  3≤c.tape.length → Full x

theorem current (a : Ready x) (h : tape x=c.tape) : Fits x c := by
  intro l
  rw [←h,(contacts x).1] at l
  refine ⟨a.2,?_⟩
  split at l
  · contradiction
  split at l
  · contradiction
  split at l
  · contradiction
  next g => simpa using g

def Follows (x : Row) (c : CTS.Config p) :=
  ∀ j<7,Fits (run x (11*j)) (iterateSource CTS.next c j)

theorem shorter (c : CTS.Config p) (j : Nat) :
    c.tape.length≤(iterateSource CTS.next c j).tape.length+j := by
  induction j generalizing c with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    have r : c.tape.length≤(CTS.next c).tape.length+1 := by
      unfold CTS.next
      cases e : c.tape with
      | nil => simp [e]
      | cons b w => cases b <;> simp
    have b := ih (CTS.next c)
    rw [iterateSource]
    omega

/-- This holds for any cyclic tag table, even if an extension changes
the data cells, patch width, write gate, decoding and eastern tail. -/
theorem capacity (a : Armed x) (g : Follows x c) : c.tape.length≤8 := by
  by_cases h : c.tape.length≤8
  · exact h
  exfalso
  apply limit a
  intro j l
  exact g j l (by have := shorter c j;omega)

/-- For the actual table, four-bit words already defeat this scheme. -/
theorem four (a : Armed x) (b d : Bool) :
    ¬ Follows x (config false [b,true,d,true]) := by
  have h : ∀ u v : Bool, ∀ j : Fin 7,
      3≤(iterateSource CTS.next (config false [u,true,v,true]) j).tape.length := by
    decide +kernel
  intro g
  exact limit a (fun j l => g j l (h b d ⟨j,l⟩))

end Rule30.Quick.Stop.Free.Port.Triplet.Limit
