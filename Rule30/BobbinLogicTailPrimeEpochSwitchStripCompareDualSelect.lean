import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareDualReload

/-! The first high at the selector identifies a local event with no
external clock. The old source then receives the comparison bit, and
the rearmed gate physically selects one of the two record payloads. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race.Dual

def board (a b : Nat) (p q : Bool) := input a b p (!q)

def time (a b : Nat) := min (left a) (right b)

def chosen (a b : Nat) (p q : Bool) := if a≤b then p else !q

def answer (a b : Nat) (p q : Bool) := if a≤b then p else q

theorem elapsed (a b : Nat) : time a b=4*min a b + (if a≤b then 5 else 7) := by
  unfold time left right
  split <;> omega

theorem selected (a b : Nat) (p q : Bool) :
    marked (board a b p q) (time a b) (chosen a b p q) := by
  rw [time,chosen,board]
  by_cases h : a≤b
  · rw [if_pos h,Nat.min_eq_left (by unfold left right;omega)]
    exact earliestLeft _ _ _ _ h
  rw [if_neg h,Nat.min_eq_right (by unfold left right;omega)]
  exact earliestRight _ _ _ _ (by omega)

theorem lower (a b : Nat) : 5≤time a b := by unfold time left right;omega

theorem odd (a b : Nat) : time a b%2=1 := by unfold time left right;omega

theorem event (a b : Nat) (p q : Bool) :
    let x := board a b p q
    let t := time a b
    (∀j,j<t → selector x j=false) ∧ selector x t=true ∧
    data x t=decide (b<a) := by
  have h := selected a b p q
  have g := contact h (lower _ _) (odd _ _)
  refine ⟨?_,(delivered h (lower _ _) (odd _ _)).1,?_⟩
  · intro j l
    have f := waiting h j l
    rw [sensors,idle,Prod.mk.injEq] at f
    exact f.1
  dsimp only
  rw [(ready (enabled h) g _ (Nat.le_refl _)).1,clock]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  unfold time left right
  omega

theorem select (a b : Nat) (p q : Bool) :
    let x := board a b p q
    let t := time a b
    firstWrite x t=false ∧
    dock x t=(!chosen a b p q,false,decide (a≤b),true) ∧
    result x t=answer a b p q := by
  have h := selected a b p q
  obtain ⟨u,v⟩ := restore h (lower _ _) (odd _ _)
  have w := reuse h (lower _ _) (odd _ _)
  dsimp only
  rw [u,v,w,(event _ _ _ _).2.2,chosen,answer]
  by_cases g : a≤b
  · rw [if_pos g,if_pos g,decide_eq_true g,decide_eq_false (by omega)]
    simp
  rw [if_neg g,if_neg g,decide_eq_false g,decide_eq_true (by omega)]
  simp

theorem sameCell (a b : Nat) (p q : Bool) :
    let x := board a b p q
    let t := time a b
    let i : Int := -2-↑t
    Rule30.run x t (i-1)=true ∧ Rule30.run x t i=decide (b<a) ∧
    Rule30.run x (t+1) (i-1)=false ∧ Rule30.run x (t+2) (i-1)=false ∧
    Rule30.run x (t+2) i=decide (a≤b) ∧ Rule30.run x (t+3) (i-1)=answer a b p q := by
  obtain ⟨d,r⟩ := (event a b p q).2
  obtain ⟨u,v,w⟩ := select a b p q
  obtain ⟨f,g⟩ := physical (board a b p q) (time a b)
  rw [f,Prod.mk.injEq,Prod.mk.injEq,Prod.mk.injEq] at v
  rw [g] at w
  rw [firstWrite,data,port,
    show (-2:Int)-↑(time a b+1:Nat)+0= -2-↑(time a b)-1 by omega] at u
  rw [data,port,Int.add_zero] at r
  exact ⟨d,r,u,v.2.1,v.2.2.1,w⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race.Dual
