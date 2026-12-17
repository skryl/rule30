import Rule30.BobbinLogicEnergyLock

/-! Preserve an arbitrary payload after taking over from an unknown
prefix. The archive accepts any incoming history at the designated
date. The other surviving highs are unspecified. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Energy
open Action (act below rep)
open Branch (Same)
set_option Elab.async false

def Contains (w v : Tape) := ∃a b,v=a++w++b

theorem Contains.joinLeft {w v : Tape} (h : Contains w v) (x : Tape) :
    Contains w (x++v) := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨x++a,b,by simp [List.append_assoc]⟩

theorem Contains.joinRight {w v : Tape} (h : Contains w v) (x : Tape) :
    Contains w (v++x) := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨a,b++x,by simp [List.append_assoc]⟩

theorem archive (n : Nat) (w : Tape) (ps : List Tape) :
    ∃v,Same n v [] ∧ ∀p ∈ ps,p.length=n → Contains w (below v p) := by
  induction ps with
  | nil => exact ⟨[],fun _ _ => rfl,by simp⟩
  | cons p ps ih =>
    obtain ⟨v,a,g⟩ := ih
    let u := Recover.code p p w
    let x := rep u (5^n)
    have e (t : Tape) (l : t.length=n) : act x t=t := Action.order _ _ _ l
    refine ⟨x++v,?_,?_⟩
    · intro t l
      rw [Action.append,e t l,a _ l]
    intro t h l
    rw [Action.below.product,e t l]
    rcases List.mem_cons.mp h with rfl|m
    · apply Contains.joinRight
      have d : 5^n-1+1=5^n := Nat.sub_add_cancel (Nat.pow_pos (by decide))
      have c : below u t=w := (Recover.realizes t t w rfl).2
      rw [show x=u++rep u (5^n-1) from by unfold x;conv => lhs;rw [←d,rep],
        Action.below.product,c]
      exact ⟨[],_,rfl⟩
    exact (g _ m l).joinLeft _

theorem payload (L : Nat) (target : Digit) (w : Tape) :
    ∃m v,∀x : State,x.ones.length≤L →
      ∃s : Tape,s.length=m ∧ Cleared v x s target ∧
        ∃a b,turns (WithSuffix x v) m=⟨target,a++w++b⟩ := by
  obtain ⟨m,v,h⟩ := uniform L target
  obtain ⟨z,e,d⟩ := archive m w (words m)
  have a : Same m (v++z) v := by
    intro t l
    rw [Action.append,e _ ((Action.length ..).trans l),Action.none]
  refine ⟨m,v++z,?_⟩
  intro x b
  obtain ⟨s,l,g,_⟩ := h x b
  have c := g.changed (z:=v++z) (by rw [l];exact a)
  have y : (act v (act x.ones s)).length=m := by rw [Action.length,Action.length,l]
  have p : Contains w (below (v++z) (act x.ones s)) := by
    rw [Action.below.product]
    exact (d _ (contains _ _ (Nat.le_of_eq y)) y).joinLeft _
  obtain ⟨u,r,f⟩ := p
  exact ⟨s,l,c,u,r,by rw [←l,c.actual,f]⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Energy
