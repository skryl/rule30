import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareRacePlan

/-! The second input edits a pair of adjacent initial cells at a
location depending only on B. It has no access to the first input's
index, age, signal or answer. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race

def site (t : Nat) : Int := -3-2*↑t

def beacon (x : Row) (t : Nat) (p : Bool) : Row := fun i =>
  if i=site t then !x i else if i=site t-1 then x i ^^ p else x i

theorem unchanged (x : Row) (t : Nat) (p : Bool) (i : Int)
    (l : i≠site t ∧ i≠site t-1) : beacon x t p i=x i := by
  rw [beacon,if_neg l.1,if_neg l.2]

theorem atSource (x : Row) (t : Nat) (p : Bool) (h : armed x) :
    armed (beacon x t p) := by
  unfold armed
  rw [unchanged _ _ _ _ (by unfold site;omega),unchanged _ _ _ _ (by unfold site;omega)]
  exact h

theorem beaconRay (x : Row) (t : Nat) (p : Bool) :
    Loop.lead x (beacon x t p) (site t) := by
  constructor
  · rw [beacon,if_pos rfl]
    cases x (site t) <;> decide
  intro i l
  exact (unchanged _ _ _ _ (by omega)).symm

theorem dataRay (x : Row) (t : Nat) :
    Loop.lead (beacon x t false) (beacon x t true) (site t-1) := by
  constructor
  · simp only [beacon,if_neg (show site t-1≠site t by omega),if_pos rfl]
    cases x (site t-1) <;> decide
  intro i l
  rw [beacon,beacon,if_neg (show i≠site t-1 by omega),if_neg (show i≠site t-1 by omega)]

theorem untouched (x : Row) (t : Nat) (p : Bool) (j : Nat) (l : j<t) :
    gate (beacon x t p) j=gate x j := by
  have h := (Loop.carry (beaconRay x t p) j).2
  unfold site at h
  rw [sensors,sensors]
  exact Prod.ext (h _ (by omega)).symm (h _ (by omega)).symm

theorem reaches (x : Row) (t : Nat) (p : Bool) :
    selector x t≠selector (beacon x t p) t := by
  have h := (Loop.carry (beaconRay x t p) t).1
  rw [site,show (-3:Int)-2*↑t+↑t= -2-↑t+ -1 by omega] at h
  exact h

theorem controls (x : Row) (t : Nat) :
    target (beacon x t false) t≠target (beacon x t true) t := by
  have h := (Loop.carry (dataRay x t) t).1
  rw [site,show (-3:Int)-2*↑t-1+↑t= -2-↑t+ -2 by omega] at h
  exact h

theorem ahead {x : Row} {t j : Nat} (h : first x t) (l : t<j) (p : Bool) :
    first (beacon x j p) t := by
  constructor
  · rw [changed,untouched _ _ _ _ l]
    exact h.1
  intro k hk
  rw [changed,untouched _ _ _ _ (by omega)]
  exact h.2 _ hk

theorem behind {x : Row} {t j : Nat} (h : first x t) (l : j<t) (p : Bool) :
    first (beacon x j p) j ∧ selector (beacon x j p) j=true := by
  have g : gate x j=idle j := Classical.byContradiction (h.2 _ l)
  rw [sensors,idle,Prod.mk.injEq] at g
  have m := reaches x j p
  rw [g.1] at m
  have f : selector (beacon x j p) j=true := by
    cases e : selector (beacon x j p) j
    · exact False.elim (m e.symm)
    rfl
  refine ⟨⟨?_,?_⟩,f⟩
  · rw [changed,sensors,f,idle]
    simp
  intro k hk
  rw [changed,untouched _ _ _ _ hk]
  exact h.2 _ (by omega)

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race
