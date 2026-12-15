import Rule30.QuickStopFreeLook

/-! The alignment and absence of a pending launch can be
read in seven samples at site three and three at site twenty.
All ten samples precede the trial of interest. -/
namespace Rule30.Quick.Stop.Free.Port.Look

def clock (x : Row) (t : Nat) :=
  33≤t ∧ (∀ r<4,run x (t-33+r) 3=idle r) ∧
  run x (t-5) 3=true ∧ run x (t-4) 3=true ∧ run x (t-1) 3=false ∧
  run x (t-25) 20=false ∧ run x (t-17) 20=true ∧ run x (t-6) 20=true

variable {x : Row} {k t : Nat}

private theorem align (h : ∀ r<4,idle (t+r)=idle r) : t%11=0 := by
  have v : ∀ i : Fin 11,(∀ j : Fin 4,idle (i.val+j.val)=idle j.val) → i.val=0 := by
    decide +kernel
  apply v ⟨t%11,by omega⟩
  intro j
  dsimp only
  rw [←h j.val j.isLt,idle,idle,show (t%11+j.val)%11=(t+j.val)%11 by omega]

theorem ready (a : Primed x) (l : 3≤k) (p : ∀ j<k,issued x j=false) :
    clock x (11*k) := by
  have e (t : Nat) (h : t<11*k) : run x t 20=(0x66f:Nat).testBit (t%11) :=
    congrArg Prod.snd (Lead.through a p (by unfold Lead.date;omega))
  refine ⟨by omega,?_,?_,?_,?_,?_,?_,?_⟩
  · intro r h
    rw [a.running p (by omega),idle,idle,show (11*k-33+r)%11=r%11 by omega]
  · rw [a.running p (by omega),idle,show (11*k-5)%11=6 by omega];decide
  · rw [a.running p (by omega),idle,show (11*k-4)%11=7 by omega];decide
  · rw [a.running p (by omega),idle,show (11*k-1)%11=10 by omega];decide
  · rw [e _ (by omega),show (11*k-25)%11=8 by omega];decide
  · rw [e _ (by omega),show (11*k-17)%11=5 by omega];decide
  rw [e _ (by omega),show (11*k-6)%11=5 by omega];decide

private theorem before (a : Primed x) (h : clock x t) (f : First (issued x) k) :
    t%11=0 ∧ t≤arrival x k := by
  obtain ⟨l,w,c,d,b,_⟩ := h
  have u : t-5<arrival x k+6 := by
    apply Nat.lt_of_not_ge
    intro y
    have q := a.armed.separate (a.first f) (t:=t-5) (by unfold arrival at y;omega) c
    rw [show t-5+1=t-4 by omega,d] at q
    contradiction
  have v := align (t:=t-33) (by
    intro i j
    rw [←(a.break_at f).1 _ (by omega),w i j])
  have y := duration_two f
  refine ⟨by omega,?_⟩
  apply Nat.le_of_not_gt
  intro r
  have m : t-1=arrival x k := by omega
  have g : run x (arrival x k) 3=true := (a.armed.loss (a.first f)).1
  rw [m,g] at b
  contradiction

theorem sync (a : Primed x) (h : clock x t) :
    t%11=0 ∧ ∀ j<t/11,issued x j=false := by
  by_cases v : ∃ k,issued x k=true
  · obtain ⟨k,f⟩ := earliest v
    obtain ⟨r,l⟩ := before a h f
    refine ⟨r,fun j g => f.2 j ?_⟩
    apply Nat.lt_of_not_ge
    intro y
    obtain ⟨s,_,_,_,_,b,c,d⟩ := h
    have u : run x (Lead.date x k) 20=(!(Lead.rhythm (Lead.date x k)).2) :=
      congrArg Prod.snd (Lead.breakAt a f)
    rw [Lead.rhythm] at u
    rcases Lead.timing a f with ⟨_,m,q⟩|⟨_,_,m,q⟩
    · rw [show Lead.date x k%11=5 by omega] at u
      rcases (by omega : Lead.date x k=t-17 ∨ Lead.date x k=t-6) with e|e
      · rw [e,c] at u;contradiction
      rw [e,d] at u;contradiction
    rw [show Lead.date x k%11=8 by omega,show Lead.date x k=t-25 by omega,b] at u
    contradiction
  have p (j : Nat) := Bool.eq_false_iff.mpr (show issued x j≠true from fun w => v ⟨_,w⟩)
  have y := align (t:=t-33) (by
    intro i l
    rw [←a.running (k:=t+1) (fun j _ => p j) (by omega),h.2.1 i l])
  exact ⟨by have := h.1;omega,fun j _ => p j⟩

end Rule30.Quick.Stop.Free.Port.Look
