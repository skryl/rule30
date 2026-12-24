import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareDualApproach

/-! The same literal four bits travel through the long blank interval
on either input. After the last four encounters with the clock the
low guard becomes high and the payload is restored. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race.Dual

abbrev Four := Bool × Bool × Bool × Bool

def next4 (v : Four) (f : Bool × Bool) : Four :=
  let (d,b,c,p) := v
  (localRule d f.1 f.2,localRule b d f.1,localRule c b d,localRule p c b)

def lane (x : Row) (t i : Nat) := nibble (Rule30.run x i) (site t+↑i)

theorem step (x : Row) (t i : Nat) :
    lane x t (i+1)=next4 (lane x t i) (flank (Rule30.run x i) (site t+↑i)) := by
  rw [lane,Rule30.run,show site t+↑(i+1:Nat)=site t+↑i+1 by omega,lane]
  generalize Rule30.run x i=y
  generalize site t+↑i=z
  unfold nibble Rule30.step next4 flank
  rw [show z+1-1=z by omega,show z+1-2=z-1 by omega,show z+1-3=z-2 by omega,
    show z+1+1=z+2 by omega,show z-1+1=z by omega,show z-1-1=z-2 by omega,
    show z-2-1=z-3 by omega,show z-2+1=z-1 by omega]

def flying (p : Bool) (i : Nat) : Four :=
  if i%2=1 then (true,false,true,!p) else (true,true,false,p)

private theorem coast (p : Bool) (i : Nat) :
    next4 (flying p i) (false,false)=flying p (i+1) := by
  unfold flying
  by_cases h : i%2=1
  · rw [if_pos h,if_neg (by omega)]
    cases p <;> rfl
  rw [if_neg h,if_pos (by omega)]
  cases p <;> rfl

theorem approach {x : Row} {t : Nat} {p : Bool} (h : marked x t p)
    (i : Nat) (l : i+4≤t) : lane x t i=flying p i := by
  induction i with
  | zero =>
    rw [lane,Rule30.run,Int.natCast_zero,Int.add_zero,h.2]
    rfl
  | succ i ih =>
    rw [step,openField h _ (by omega),ih (by omega),coast]

theorem landed {x : Row} {t : Nat} {p : Bool} (h : marked x t p)
    (l : 5≤t) (a : t%2=1) : lane x t t=(true,true,true,p) := by
  let i := t-4
  have e : i+4=t := by unfold i;omega
  obtain ⟨u,v,w,y⟩ := terminalField h a i e
  dsimp only at u v w y
  have g := approach h i (by omega)
  rw [flying,if_pos (by omega)] at g
  have b : lane x t (i+4)=(true,true,true,p) := by
    rw [step x t (i+3),step x t (i+2),step x t (i+1),step x t i,u,v,w,y,g]
    cases p <;> rfl
  rw [e] at b
  exact b

theorem delivered {x : Row} {t : Nat} {p : Bool} (h : marked x t p)
    (l : 5≤t) (a : t%2=1) :
    selector x t=true ∧ target x t=true ∧ port x t (-3)=true ∧ port x t (-4)=p := by
  have g := landed h l a
  rw [lane,nibble,site,
    show (-3:Int)-2*↑t+↑t= -2-↑t+ -1 by omega,
    show (-2:Int)-↑t+ -1-1= -2-↑t+ -2 by omega,
    show (-2:Int)-↑t+ -1-2= -2-↑t+ -3 by omega,
    show (-2:Int)-↑t+ -1-3= -2-↑t+ -4 by omega,
    Prod.mk.injEq,Prod.mk.injEq,Prod.mk.injEq] at g
  exact g

theorem contact {x : Row} {t : Nat} {p : Bool} (h : marked x t p)
    (l : 5≤t) (a : t%2=1) : first x t := by
  constructor
  · rw [changed,sensors,(delivered h l a).1,idle]
    simp
  exact fun i g f => f (waiting h i g)

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race.Dual
