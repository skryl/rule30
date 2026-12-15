import Rule30.CompassGrowthCounterRaceResult

/-!
Both decrement tests have fixed raw input and output sites.
Each uses exactly one local Rule 30 update. A changed test input
changes its actual write.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Queue.Flare (bit)
open Center (word_bit)
open Center.Reverse (word short)

def probeY (x y i : Nat) := run (seed x y) (286*i+25)
def probeX (x y i : Nat) := run (seed x y) (286*i+52)
def outputY (z : Row) := step z 1
def outputX (z : Row) := step z 3

variable {x y i : Nat}

private theorem closeY (y : Nat) :
    run (upper y) (286*y+25) 1=false ∧ run (upper y) (286*y+25) 2=false := by
  have a := ((incoming y).run (286*y+25)).2
  unfold Queue.Flare.center Queue.Flare.site at a
  rw [show (18+(286*y+25))%26=17 by omega,
    show (9:Int)+13*↑(11*y+1:Nat)-↑((18+(286*y+25))/2:Nat)=1 by omega] at a
  have f : ∀ k : Fin 32, (Queue.Flare.flight 17).testBit k.val=true →
      k.val.testBit 0=false ∧ k.val.testBit 1=false := by decide +kernel
  have z := f ⟨word (run (upper y) (286*y+25)) 1 5,short ..⟩ a
  dsimp only at z
  rw [word_bit _ _ (by decide),word_bit _ _ (by decide)] at z
  exact z

theorem yRead (a : i≤x) (b : i≤y) :
    let z := probeY x y i
    z 0=true ∧ z 1=false ∧ z 2=decide (i≠y) := by
  have f (j : Int) (l : 0≤j) (u : j≤2) :
      probeY x y i j=run (upper y) (286*i+25) j :=
    above _ _ _ (by unfold right change;omega)
  have g (j : Int) (l : 0≤j) (u : j≤2) (m : j=0 ∨ i<y) :
      probeY x y i j=bit (129+j) := by
    rw [f j l u,before _ _ (by unfold head;omega),periodic]
    apply Queue.Flare.same
    omega
  refine ⟨(g _ (by decide) (by decide) (.inl rfl)).trans (by decide),?_⟩
  by_cases l : i=y
  · subst i
    rw [f 1 (by decide) (by decide),f 2 (by decide) (by decide),decide_eq_false (by simp)]
    exact closeY y
  rw [g 1 (by decide) (by decide) (.inr (by omega)),g 2 (by decide) (by decide) (.inr (by omega)),
    decide_eq_true l]
  decide

theorem xRead (a : i≤x) (b : i<y) :
    let z := probeX x y i
    z 2=false ∧ z 3=false ∧ z 4=decide (i≠x) := by
  dsimp only
  by_cases l : i=x
  · subst i
    have f (j : Int) (m : 2≤j) (n : j≤4) :
        probeX x y x j=cell 3 (14-j).toNat := by
      rw [probeX,beneath b (by unfold change;omega) (by omega)]
      have v := trace x (t:=286*x+52) (d:=3) (by decide) (by unfold change;omega)
        (14-j).toNat (by omega)
      rwa [show (17:Int)-↑(3:Nat)-↑(14-j).toNat=j by omega] at v
    rw [f 2 (by decide) (by decide),f 3 (by decide) (by decide),f 4 (by decide) (by decide),
      decide_eq_false (by simp)]
    decide
  have f (j : Int) (m : 2≤j) (n : j≤4) :
      probeX x y i j=bit (38+j) := by
    rw [probeX,above _ _ _ (by unfold right change;omega),
      before _ _ (by unfold head;omega),periodic]
    apply Queue.Flare.same
    omega
  rw [f 2 (by decide) (by decide),f 3 (by decide) (by decide),f 4 (by decide) (by decide),
    decide_eq_true l]
  decide

theorem yGate (a : i≤x) (b : i≤y) :
    let z := probeY x y i
    outputY z=decide (i=y) ∧ ∀ v,outputY (Growth.replace z 2 v)=(!v) := by
  obtain ⟨l,m,r⟩ := yRead a b
  have f (z : Row) : outputY z=localRule (z 0) (z 1) (z 2) := rfl
  constructor
  · rw [f,l,m,r]
    by_cases e : i=y <;> simp [e,localRule]
  intro v
  rw [f]
  simp [Growth.replace,l,m,localRule]

theorem xGate (a : i≤x) (b : i<y) :
    let z := probeX x y i
    outputX z=decide (i≠x) ∧ ∀ v,outputX (Growth.replace z 4 v)=v := by
  obtain ⟨l,m,r⟩ := xRead a b
  have f (z : Row) : outputX z=localRule (z 2) (z 3) (z 4) := rfl
  constructor
  · rw [f,l,m,r]
    simp [localRule]
  intro v
  rw [f]
  simp [Growth.replace,l,m,localRule]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
