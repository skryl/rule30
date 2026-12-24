import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareRacePins

/-! A first arrival drives a conditional write. The propagated
toggle on the eastern side of the pair is high at a B arrival and
low at an A arrival. Two more Rule 30 steps store either the previous
result or its complement, selected by that physical test. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race

def clock (i : Nat) := decide (2≤i%4)

private theorem advanceClock (i : Nat) :
    (decide (i%2=1) ^^ clock i)=clock (i+1) := by
  unfold clock
  apply Bool.eq_iff_iff.mpr
  simp
  omega

theorem ready {x : Row} {t : Nat} (a : armed x) (h : first x t)
    (i : Nat) (l : i≤t) : data x i=clock i ∧ port x i 1=true := by
  induction i with
  | zero => exact a
  | succ i ih =>
    obtain ⟨u,v⟩ := ih (by omega)
    have g : gate x i=idle i := Classical.byContradiction (h.2 _ (by omega))
    rw [sensors,idle,Prod.mk.injEq] at g
    constructor
    · rw [write,g.1,g.2,u,Bool.false_or,advanceClock]
    rw [wire]
    change localRule (selector x i) (data x i) (port x i 1)=true
    rw [g.1,v]
    simp [localRule]

def firstWrite (x : Row) (t : Nat) := data x (t+1)

def secondWrite (x : Row) (t : Nat) := port x (t+2) 2

def hold (x : Row) (t : Nat) := selector x t && data x t

theorem gateLaw (x : Row) (t : Nat) (g : port x t 1=true) :
    secondWrite x t=(firstWrite x t ^^ !hold x t) := by
  have u : port x (t+1) 1=(!selector x t) := by
    rw [wire]
    change localRule (selector x t) (data x t) (port x t 1)=_
    rw [g]
    simp [localRule]
  have v : port x (t+1) 2=(!data x t) := by
    rw [wire]
    change localRule (data x t) (port x t 1) (port x t 2)=_
    rw [g]
    simp [localRule]
  rw [secondWrite,wire x (t+1) 2]
  change localRule (firstWrite x t) (port x (t+1) 1) (port x (t+1) 2)=_
  rw [u,v,localRule,hold]
  generalize selector x t=d
  generalize data x t=r
  cases d <;> cases r <;> rfl

theorem earlierWrite {x : Row} {t : Nat} (a : armed x) (h : first x t)
    (i : Nat) (l : i<t) : secondWrite x i=(!firstWrite x i) := by
  have u : gate x i=idle i := Classical.byContradiction (h.2 _ l)
  rw [sensors,idle,Prod.mk.injEq] at u
  rw [gateLaw _ _ (ready a h i (by omega)).2,hold,u.1]
  simp

theorem invert {x : Row} {t : Nat} (a : armed x) (h : first x t)
    (l : t%4<2) : data x t=false ∧ secondWrite x t=(!firstWrite x t) := by
  obtain ⟨u,v⟩ := ready a h t (Nat.le_refl _)
  rw [clock,decide_eq_false (by omega)] at u
  rw [gateLaw _ _ v,hold,u]
  simp

theorem retain {x : Row} {t : Nat} (a : armed x) (h : first x t)
    (l : t%4=2) (f : selector x t=true) :
    data x t=true ∧ secondWrite x t=firstWrite x t := by
  obtain ⟨u,v⟩ := ready a h t (Nat.le_refl _)
  rw [clock,decide_eq_true (by omega)] at u
  rw [gateLaw _ _ v,hold,u,f]
  simp

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race
