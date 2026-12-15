import Rule30.QuickStopFreeMapReader

/-! A disagreement with an earlier copy cannot disappear
on every pair east of it. In particular, the post-break
period-eleven obstruction spreads to every eastern pair. -/
namespace Rule30.Quick.Stop.Free.Port.Lead

def pair (x : Row) (i : Int) := (x i,x (i+1))

def differs (x : Row) (i : Int) (p t : Nat) :=
  pair (run x t) i≠pair (run x (t+p)) i

variable {x : Row} {i : Int} {p t k : Nat}

private theorem left {a b : Row} (e : pair a (i+1)=pair b (i+1))
    (g : pair (step a) (i+1)=pair (step b) (i+1)) : pair a i=pair b i := by
  have m := congrArg Prod.fst g
  change step a (i+1)=step b (i+1) at m
  rw [step,step,localRule,localRule,show i+1-1=i by omega] at m
  have u : a (i+1)=b (i+1) := congrArg Prod.fst e
  have v : a (i+1+1)=b (i+1+1) := congrArg Prod.snd e
  rw [u,v,Bool.xor_left_inj] at m
  rw [pair,pair,m,u]

theorem propagate (a : differs x i p t) (n : Nat) :
    ∃ d,d≤n ∧ differs x (i+↑n) p (t+d) := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,by simpa using a⟩
  | succ n ih =>
    obtain ⟨d,l,b⟩ := ih
    rw [show i+↑(n+1:Nat)=i+↑n+1 by omega]
    by_cases h : differs x (i+↑n+1) p (t+d)
    · exact ⟨d,by omega,h⟩
    refine ⟨d+1,by omega,?_⟩
    unfold differs at *
    intro g
    rw [←Nat.add_assoc,show t+d+1+p=t+d+p+1 by omega,run,run] at g
    exact b (left (Classical.byContradiction h) g)

def restores (x : Row) (i : Int) :=
  ∃ t,∀ u,t≤u → pair (run x u) i=pair (run x (u+11)) i

theorem east (e : Map.Loss x t) (n u : Nat) (l : t≤u) :
    ∃ d,d<34+n ∧ differs x (3+↑n) 11 (u+d) := by
  obtain ⟨j,m,b⟩ := e.2.2.1 u l
  have v : differs x 3 11 (u+j) := fun h => b (congrArg Prod.fst h)
  obtain ⟨i,y,g⟩ := propagate v n
  exact ⟨j+i,by omega,by rw [←Nat.add_assoc];exact g⟩

theorem permanent (e : Map.Loss x t) (n : Nat) : ¬restores x (3+↑n) := by
  rintro ⟨u,h⟩
  obtain ⟨i,_,g⟩ := east e n (u+t) (by omega)
  exact g (h _ (by omega))

end Rule30.Quick.Stop.Free.Port.Lead
