import Rule30.PentaInputLatch

/-! Any first incoming high triggers the receiving wave, regardless
of all subsequent input values. No clock is fed into advance. -/
namespace Rule30.Penta.Slant.Difference.Input.Listen
set_option Elab.async false

def FirstWire (a : Bits) (u : Nat) :=
  0<u ∧ a u=true ∧ ∀v,0<v → v<u → a v=false

variable {a : Bits} {u t : Nat}

theorem lock (u : Nat) : Aligned (sample u) 16 := by
  unfold Aligned sample anchor;omega

theorem FirstWire.earlier (h : FirstWire a u) (e : t<sample u) : Earlier a t := by
  intro k p b
  have l : u≤k := by
    by_cases z : k<u
    · rw [h.2.2 _ p z] at b;contradiction
    omega
  unfold sample at *
  omega

theorem FirstWire.start (h : FirstWire a u) :
    (state a (sample u)).field=shot 16 ∧ (state a (sample u)).recent=signature := by
  obtain ⟨t,e⟩ : ∃t,sample u=t+1 := by
    refine ⟨sample u-1,?_⟩
    unfold sample;omega
  obtain ⟨x,y,z⟩ := prior (h.earlier (t:=t) (by omega))
  have b := (stepRef t).2.mpr (by unfold sample at e;omega)
  have q := (pending z).mpr ⟨u,h.1,by unfold sample at e;omega,h.2.1⟩
  have g := (lock u).high
  rw [e] at g ⊢
  simp only [state,advance,x,y,grounds,(stepRef t).1,b,decide_true,q,Bool.true_and,
    and_true]
  exact g

theorem FirstWire.launched (h : FirstWire a u) (e : t≤136) :
    (state a (sample u+t)).field=run (shot 16) t ∧
    (state a (sample u+t)).recent=after t := by
  induction t with
  | zero =>
    rw [Nat.add_zero,show after 0=signature by decide +kernel]
    exact h.start
  | succ t ih =>
    obtain ⟨x,y⟩ := ih (by omega)
    obtain ⟨v,d⟩ := delay (t:=t) (by omega)
    rw [←Nat.add_assoc]
    simp only [state,advance,x,y,v,decide_eq_false d,Bool.false_and]
    simp [run]

theorem FirstWire.sent (h : FirstWire a u) : Sent (field a) (sample u) 16 where
  aligned := lock _
  prior := by
    intro t b
    rw [field,(prior (h.earlier b)).1];rfl
  send := by
    intro i _
    rw [field,h.start.1]
  ordinary := by
    intro t i b
    by_cases v : i=179
    · have l : t+1≤136 := by unfold port anchor at b;omega
      rw [field,field,(h.launched l).1,(h.launched (t:=t) (by omega)).1]
      rfl
    rw [←Nat.add_assoc,away _ _ _ v]

theorem FirstWire.first (h : FirstWire a u) :
    firstEnd (field a) (sample u+1224) := by
  rw [show sample u+1224=date (sample u) 16 by unfold date;omega]
  exact h.sent.first

theorem unmarked (g : ¬∃u,0<u ∧ a u=true) (t : Nat) :
    field a t=ground t :=
  (prior (a:=a) (t:=t) fun u p b => False.elim (g ⟨u,p,b⟩)).1

theorem someWire (g : ∃u,0<u ∧ a u=true) : ∃u,FirstWire a u := by
  obtain ⟨u,p,b⟩ := g
  obtain ⟨k,l,e⟩ := least (a:=fun k => a (k+1)) ⟨u-1,by change a (u-1+1)=true;rw [show u-1+1=u by omega];exact b⟩
  refine ⟨k+1,by omega,l,?_⟩
  intro v z f
  rw [←Nat.sub_add_cancel z]
  exact e _ (by omega)

theorem exact (a : Bits) : alarm (field a) ↔ ∃u,0<u ∧ a u=true := by
  constructor
  · intro w
    apply Classical.byContradiction
    intro g
    apply normal _ w
    intro t;rw [unmarked g];rfl
  intro g
  obtain ⟨u,h⟩ := someWire g
  exact h.sent.alarm

end Rule30.Penta.Slant.Difference.Input.Listen
