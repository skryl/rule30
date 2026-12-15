import Rule30.QuickStopFreeReset
import Rule30.QuickStopBreak

/-! The operand at each trial is a window of the evolving row.
There is no input stream on the western side of this circuit. -/
namespace Rule30.Quick.Stop.Free

def trial (x : Row) (k : Nat) := hit (run x (11*k))

def reports (x : Row) (t : Nat) :=
  4≤t ∧ run x (t-4) 3=true ∧ run x (t-3) 3=true ∧
    run x (t-2) 3=true ∧ run x (t-1) 3=false ∧ run x t 3=true

variable {x : Row} {k t : Nat}

theorem Armed.visit (a : Armed x) (e : ∀ j<k,trial x j=false) :
    Armed (run x (11*k)) := by
  induction k with
  | zero => exact a
  | succ k ih =>
    rw [Nat.mul_succ,run_add]
    exact (ih (fun j l => e j (by omega))).reset (e k (by omega))

theorem Armed.candidate (a : Armed x) (e : ∀ j<k,trial x j=false) :
    run x (11*k+9) 4=trial x k ∧ run x (11*k+10) 3=trial x k := by
  rw [run_add,run_add]
  have h := a.visit e
  exact ⟨(h.read (t:=9) (by decide)).2 rfl,by simpa [trial] using
    (h.read (t:=10) (by decide)).1⟩

theorem Armed.through (a : Armed x) (e : ∀ j<k,trial x j=false) (l : t<11*k+10) :
    run x t 3=idle t := by
  have h := (a.visit (k:=t/11) (fun j u => e _ (by omega))).read (t:=t%11) (by omega)
  rw [←run_add,show 11*(t/11)+t%11=t by omega] at h
  rw [h.1,idle]
  split
  · rw [show hit (run x (11*(t/11)))=false from e _ (by omega),‹t%11=10›]
    decide
  rfl

theorem Armed.loss (a : Armed x) (e : First (trial x) k) :
    run x (11*k+10) 3=true ∧ idle (11*k+10)=false ∧
    ∀ t<11*k+10,run x t 3=idle t := by
  refine ⟨(a.candidate e.2).2.trans e.1,?_,fun _ => a.through e.2⟩
  rw [idle,show (11*k+10)%11=10 by omega]
  decide

theorem Armed.compare (a : Armed x) (e : First (trial x) k) (u : 0<k) :
    run x (11*k+10-11) 3=false ∧ run x (11*k+10) 3=true ∧
    ∀ t<11*k+10,11≤t → run x t 3=run x (t-11) 3 := by
  obtain ⟨v,w,g⟩ := a.loss e
  refine ⟨?_,v,?_⟩
  · rw [g _ (by omega),←period,Nat.sub_add_cancel (by omega),w]
  intro t l m
  rw [g _ l,g _ (by omega),←period (t-11),Nat.sub_add_cancel m]

theorem Armed.fired (a : Armed x) (e : First (trial x) k) :
    Latched (run x (11*k+33)) := by
  rw [run_add]
  exact (a.visit e.2).latch e.1

private theorem sequence : ∀ t : Fin 18, ∀ j : Fin (layer true t.val).size,
    4≤(layer true t.val).width ∧
    ((layer true t.val).get j.val).testBit 3=(0x19df5:Nat).testBit t.val := by
  decide +kernel

theorem Armed.after (a : Armed x) (e : First (trial x) k) (l : t<18) :
    run x (11*k+t) 3=(0x19df5:Nat).testBit t := by
  have b := a.visit e.2
  have m : hit (run x (11*k))=true := e.1
  have v := round b (t:=t) (by rw [m];change t≤33;omega)
  rw [m] at v
  obtain ⟨i,q⟩ := v.2
  obtain ⟨d,f⟩ := sequence ⟨t,l⟩ i
  change 4≤(layer true t).width at d
  rw [←q,←Agree.truncate _ _ _ (by omega),low_bit _ (by decide)] at f
  rw [run_add]
  exact f

private theorem noPair : ∀ t : Fin 33,16≤t.val → ∀ j : Fin (layer true t.val).size,
    let s := layer true t.val
    let z := s.get j.val
    4≤s.width ∧ (z.testBit 3=true → z.testBit 2=true) := by
  decide +kernel

theorem Armed.separate (a : Armed x) (e : First (trial x) k)
    (l : 11*k+16≤t) (q : run x t 3=true) : run x (t+1) 3=false := by
  have z : run x t 2=true := by
    by_cases h : t<11*k+33
    · let r := t-11*k
      have v : 16≤r ∧ r<33 := by unfold r;omega
      have m : hit (run x (11*k))=true := e.1
      have y := round (a.visit e.2) (t:=r) (by rw [m];exact Nat.le_of_lt v.2)
      rw [m,←run_add,show 11*k+r=t by unfold r;omega] at y
      obtain ⟨j,g⟩ := y.2
      have b : 4≤(layer true r).width := (noPair ⟨r,v.2⟩ v.1 j).1
      have u := (noPair ⟨r,v.2⟩ v.1 j).2
      dsimp only at u
      rw [←g,←Agree.truncate _ _ 3 (by omega),←Agree.truncate _ _ 2 (by omega),
        low_bit _ (by decide),low_bit _ (by decide)] at u
      exact u q
    let r := t-(11*k+33)
    have y := (a.fired e).read r
    rw [←run_add,show 11*k+33+r=t by unfold r;omega] at y
    rw [y.1]
    by_cases g : r%11=1 ∨ r%11=3 ∨ r%11=8 ∨ r%11=10
    · rcases g with g|g|g|g <;> rw [g] <;> decide
    have m := y.2 (by omega)
    rw [q] at m
    exact (show ∀ d : Fin 11,true=(0x20:Nat).testBit d.val →
      (0x7af:Nat).testBit d.val=true by decide +kernel) ⟨_,by omega⟩ m
  change localRule (run x t 2) (run x t 3) (run x t 4)=false
  rw [q,z]
  rfl

end Rule30.Quick.Stop.Free
