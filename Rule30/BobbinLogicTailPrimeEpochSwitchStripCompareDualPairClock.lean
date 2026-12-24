import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareDualPairFlight

/-! The comparison is represented by the source bit at the first
high of the selector. The neighbouring bits are known as well. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race.Dual.Pair

def record (x : Row) (t : Nat) : Six :=
  (selector x t,target x t,port x t (-3),port x t (-4),port x t (-5),port x t (-6))

theorem window (x : Row) (t : Nat) : record x t=lane x t t := by
  unfold record selector target port lane atSix site
  rw [show (-3:Int)-2*↑t+↑t= -2-↑t+ -1 by omega,
    show (-2:Int)-↑t+ -1-1= -2-↑t+ -2 by omega,
    show (-2:Int)-↑t+ -1-2= -2-↑t+ -3 by omega,
    show (-2:Int)-↑t+ -1-3= -2-↑t+ -4 by omega,
    show (-2:Int)-↑t+ -1-4= -2-↑t+ -5 by omega,
    show (-2:Int)-↑t+ -1-5= -2-↑t+ -6 by omega]

theorem encounter {x : Row} {s p e r : Bool} {a : Nat} (h : holds x s a p e r) :
    let t := tick s a
    (∀i,i<t → selector x i=false) ∧ selector x t=true ∧ first x t := by
  have g := landed h
  rw [←window] at g
  have u : selector x (tick s a)=true := congrArg Prod.fst g
  refine ⟨?_,u,?_,fun i l f => f (wait h.1 i l)⟩
  · intro i l
    have k := wait h.1 i l
    rw [sensors,idle,Prod.mk.injEq] at k
    exact k.1
  dsimp only
  rw [changed,sensors,u,idle]
  simp

private theorem high {x : Row} {s p e r : Bool} {a : Nat} (h : holds x s a p e r) :
    armed x := by
  rw [armed,h.1 _ (by unfold site;omega),h.1 _ (by unfold site;omega)]
  exact armedBase

private theorem pairAt {x : Row} {t : Nat} (u : armed x) (h : first x t)
    (i : Nat) (l : i<t) : port x (i+1) 2=(!clock i) := by
  have g := ready u h i (by omega)
  rw [wire]
  change localRule (data x i) (port x i 1) (port x i 2)=_
  rw [g.1,g.2]
  simp [localRule]

private theorem tripleAt {x : Row} {t : Nat} (u : armed x) (h : first x t)
    (i : Nat) (l : i≤t) (m : 2≤i) (f : i%4=3) : port x i 3=false := by
  have g := pairAt u h (i-2) (by omega)
  rw [show i-2+1=i-1 by omega,clock,decide_eq_false (by omega)] at g
  have e := wire x (i-1) 3
  rw [show i-1+1=i by omega] at e
  change port x i 3=localRule (port x (i-1) 1) (port x (i-1) 2) (port x (i-1) 3) at e
  rw [e,(ready u h (i-1) (by omega)).2,g]
  simp [localRule]

theorem headerAt {x : Row} {s p e r : Bool} {a : Nat} (h : holds x s a p e r) :
    let t := tick s a
    data x t=s ∧ port x t 1=true ∧ port x t 2=(!s) ∧ (s=true → port x t 3=false) := by
  let t := tick s a
  have m : t%4=if s then 3 else 1 := by unfold t;cases s <;> simp [tick] <;> omega
  have l : 4≤t := by unfold t;cases s <;> simp [tick] <;> omega
  have z : first x t := (encounter h).2.2
  have u := high h
  obtain ⟨f,g⟩ := ready u z t (Nat.le_refl _)
  have j := pairAt u z (t-1) (by omega)
  have k : (t-1)%4=if s then 2 else 0 := by cases s <;> simp at m ⊢ <;> omega
  have b : clock (t-1)=s := by unfold clock;rw [k];cases s <;> rfl
  rw [show t-1+1=t by omega,b] at j
  refine ⟨?_,g,j,?_⟩
  · have c : clock t=s := by unfold clock;rw [m];cases s <;> rfl
    exact f.trans c
  intro hs
  rw [if_pos hs] at m
  exact tripleAt u z t (Nat.le_refl _) (by omega) m

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race.Dual.Pair
