import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareDualFlight

/-! Two ticks after the comparison the physical source is in the
same place, its neighbour is high again, the selector has cleared,
and the next target contains the complement of the chosen payload.
That next gate reads the comparison result. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race.Dual

def dock (x : Row) (t : Nat) :=
  (port x (t+2) 0,port x (t+2) 1,port x (t+2) 2,port x (t+2) 3)

def result (x : Row) (t : Nat) := port x (t+3) 2

private theorem two {x : Row} {t : Nat} (a : armed x) (h : first x t)
    (i : Nat) (l : i<t) : port x (i+1) 2=(!clock i) := by
  obtain ⟨u,v⟩ := ready a h i (by omega)
  rw [wire]
  change localRule (data x i) (port x i 1) (port x i 2)=_
  rw [u,v]
  simp [localRule]

private theorem third {x : Row} {t : Nat} (a : armed x) (h : first x t)
    (l : 5≤t) (f : t%2=1) :
    data x t=false ∨ port x (t+1) 3=true := by
  by_cases m : t%4<2
  · left
    rw [(ready a h t (Nat.le_refl _)).1,clock,decide_eq_false (by omega)]
  right
  have r := two a h (t-1) (by omega)
  have s := two a h (t-2) (by omega)
  rw [show t-1+1=t by omega,clock,decide_eq_true (by omega)] at r
  rw [show t-2+1=t-1 by omega,clock,decide_eq_false (by omega)] at s
  have u : port x t 3=false := by
    have g := wire x (t-1) 3
    rw [show t-1+1=t by omega] at g
    change port x t 3=localRule (port x (t-1) 1) (port x (t-1) 2)
      (port x (t-1) 3) at g
    rw [g,(ready a h (t-1) (by omega)).2,s]
    simp [localRule]
  rw [wire]
  change localRule (port x t 1) (port x t 2) (port x t 3)=true
  rw [(ready a h t (Nat.le_refl _)).2,r,u]
  rfl

private theorem transit {x : Row} {t : Nat} {p : Bool} (h : marked x t p)
    (l : 5≤t) (a : t%2=1) :
    port x (t+1) (-2)=(!p) ∧ port x (t+1) (-1)=false ∧
    port x (t+1) 0=false ∧ port x (t+1) 1=false ∧ port x (t+1) 2=(!data x t) := by
  obtain ⟨d,b,c,w⟩ := delivered h l a
  have g := (ready (enabled h) (contact h l a) t (Nat.le_refl _)).2
  rw [wire,wire,wire,wire,wire]
  change localRule (port x t (-4)) (port x t (-3)) (target x t)=(!p) ∧
    localRule (port x t (-3)) (target x t) (selector x t)=false ∧
    localRule (target x t) (selector x t) (data x t)=false ∧
    localRule (selector x t) (data x t) (port x t 1)=false ∧
    localRule (data x t) (port x t 1) (port x t 2)=(!data x t)
  rw [d,b,c,w,g]
  simp [localRule]

theorem restore {x : Row} {t : Nat} {p : Bool} (h : marked x t p)
    (l : 5≤t) (a : t%2=1) :
    firstWrite x t=false ∧ dock x t=(!p,false,!data x t,true) := by
  obtain ⟨b,c,d,e,f⟩ := transit h l a
  refine ⟨d,?_⟩
  rw [dock,wire x (t+1) 0,wire x (t+1) 1,wire x (t+1) 2,wire x (t+1) 3]
  simp only [show (0:Int)-2= -2 by decide,show (0:Int)-1= -1 by decide,
    show (1:Int)-2= -1 by decide,show (1:Int)-1=0 by decide,
    show (2:Int)-2=0 by decide,show (2:Int)-1=1 by decide,
    show (3:Int)-2=1 by decide,show (3:Int)-1=2 by decide,b,c,d,e,f]
  rcases third (enabled h) (contact h l a) l a with r|r <;> rw [r] <;> simp [localRule]

theorem reuse {x : Row} {t : Nat} {p : Bool} (h : marked x t p)
    (l : 5≤t) (a : t%2=1) : result x t=(p ^^ data x t) := by
  have g := (restore h l a).2
  rw [dock,Prod.mk.injEq,Prod.mk.injEq,Prod.mk.injEq] at g
  rw [result,wire x (t+2) 2]
  change localRule (port x (t+2) 0) (port x (t+2) 1) (port x (t+2) 2)=_
  rw [g.1,g.2.1,g.2.2.1]
  cases p <;> cases data x t <;> rfl

theorem physical (x : Row) (t : Nat) :
    let i : Int := -2-↑t
    dock x t=(Rule30.run x (t+2) (i-2),Rule30.run x (t+2) (i-1),
      Rule30.run x (t+2) i,Rule30.run x (t+2) (i+1)) ∧
      result x t=Rule30.run x (t+3) (i-1) := by
  dsimp only [dock,result,port]
  rw [show (-2:Int)-↑(t+2:Nat)+0= -2-↑t-2 by omega,
    show (-2:Int)-↑(t+2:Nat)+1= -2-↑t-1 by omega,
    show (-2:Int)-↑(t+2:Nat)+2= -2-↑t by omega,
    show (-2:Int)-↑(t+2:Nat)+3= -2-↑t+1 by omega,
    show (-2:Int)-↑(t+3:Nat)+2= -2-↑t-1 by omega]
  exact ⟨rfl,rfl⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race.Dual
