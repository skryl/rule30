import Rule30.CompassGrowthCounterRaceDualPins

/-!
At the Y read the near pulse uses site 2. If it is absent,
equality of two adjacent shield sites distinguishes an exhausted
high line from a longer line. The two tests use the same row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Dual
open Queue.Flare (bit)
open Center (word_bit)
open Center.Reverse (word short)
open Select (spin)
open Stop (detector)

def yPulse (z : Row) := step z 1
def yShield (i : Nat) (z : Row) := decide (z (gate i+3)=z (gate i+4))

variable {x y i : Nat} {b : Bool}

theorem front (a : i≤x) {j : Int} (l : -3≤j) :
    rowY x y b i j=run (rail y b) (yTime i) j := by
  have h := order a
  exact ahead _ _ _ _ (by unfold right change yTime;omega)

theorem close (a : y≤x) (h : spin b y=false) :
    rowY x y b y 1=false ∧ rowY x y b y 2=false := by
  have u := (cut y b).1.front ((cut y b).2.trans h)
  have v := (u.run (208*clock y-1)).2
  have q := room y
  unfold Queue.Flare.center Queue.Flare.site number at v
  rw [←run_add,←run_add,show clock y+(26+(208*clock y-1))=yTime y by unfold yTime;omega,
    show (18+(208*clock y-1))%26=17 by omega,
    show (9:Int)+13*↑(8*clock y:Nat)-↑((18+(208*clock y-1))/2:Nat)=1 by omega] at v
  have f : ∀ k : Fin 32, (Queue.Flare.flight 17).testBit k.val=true →
      k.val.testBit 0=false ∧ k.val.testBit 1=false := by decide +kernel
  have z := f ⟨word (run (rail y b) (yTime y)) 1 5,short ..⟩ v
  dsimp only at z
  rw [word_bit _ _ (by decide),word_bit _ _ (by decide)] at z
  rw [front a (by decide),front a (by decide)]
  exact z

theorem probe (a : i≤x) (g : i≤y) (b : Bool) :
    let z := rowY x y b i
    z 0=true ∧ z 1=false ∧ z 2=decide (i≠y ∨ spin b y=true) := by
  have u := order g
  have p := room y
  have f (j : Int) (l : 0≤j) (w : j≤2) (d : j=0 ∨ i≠y ∨ spin b y=true) :
      rowY x y b i j=bit (129+j) := by
    have h : 2*j+↑(yTime i)<↑(due y) ∨ spin b y=true := by
      rcases d with rfl|r|e
      · exact .inl (by unfold yTime due;omega)
      · have k := twice (show i<y by omega)
        have v := room i
        exact .inl (by unfold yTime due;omega)
      exact .inr e
    rw [front a (by omega),far (by omega) h,periodic]
    apply Queue.Flare.same
    unfold yTime clock
    omega
  refine ⟨(f _ (by decide) (by decide) (.inl rfl)).trans (by decide),?_⟩
  by_cases m : i≠y ∨ spin b y=true
  · rw [f 1 (by decide) (by decide) (.inr m),f 2 (by decide) (by decide) (.inr m),
      decide_eq_true m];decide
  rw [decide_eq_false m,show i=y by omega]
  exact close (by omega) (by cases e : spin b y; rfl;exact False.elim (m (.inr e)))

theorem pulse (a : i≤x) (g : i≤y) (b : Bool) :
    yPulse (rowY x y b i)=decide (i=y ∧ spin b y=false) := by
  obtain ⟨l,m,r⟩ := probe a g b
  change localRule (rowY x y b i 0) (rowY x y b i 1) (rowY x y b i 2)=_
  rw [l,m,r]
  by_cases z : i=y <;> cases e : spin b y <;> simp [localRule,z,e]

theorem awake (a : y≤x) (h : spin b y=true) : yShield y (rowY x y b y)=true := by
  have f := ((cut y b).1.protected ((cut y b).2.trans h) (208*clock y+25)).2
  rw [←run_add,show clock y+(208*clock y+25)=yTime y by unfold yTime;omega,
    show (208*clock y+25)%11=3 by unfold clock;omega] at f
  have u : ∀ k : Fin 512,(Queue.Flare.shield 3).testBit k.val=true →
      k.val.testBit 3=k.val.testBit 4 := by decide +kernel
  have v := u ⟨word (run (rail y b) (yTime y)) (gate y) 9,short ..⟩ f
  dsimp only at v
  rw [word_bit _ _ (by decide),word_bit _ _ (by decide)] at v
  rw [yShield,front a (by unfold gate Queue.Flare.gate;omega),
    front a (by unfold gate Queue.Flare.gate;omega)]
  exact decide_eq_true v

theorem asleep (a : i≤x) (g : i<y) (b : Bool) : yShield i (rowY x y b i)=false := by
  have f (k : Int) (l : 3≤k) (u : k≤4) : rowY x y b i (gate i+k)=bit (18+39*3+k) := by
    rw [front a (by unfold gate Queue.Flare.gate;omega),
      pure g (by omega) (by unfold yTime due;omega),periodic]
    apply Queue.Flare.same
    unfold gate Queue.Flare.gate number yTime clock
    omega
  rw [yShield,f _ (by decide) (by decide),f _ (by decide) (by decide)]
  decide

theorem editY (a : i≤x) (g : i≤y) (b v : Bool) :
    detector.fires (step (Growth.replace (rowY x y b i) 2 v)) ↔ v=false := by
  have p := room y
  have q := order g
  have e (k : Int) (l : -3≤k) (u : k≤1) : rowY x y b i k=bit (129+k) := by
    by_cases s : k=1
    · subst k;rw [(probe a g b).2.1];decide
    rw [front a l,far (by omega) (.inl (by unfold yTime due;omega)),periodic]
    apply Queue.Flare.same
    unfold yTime clock;omega
  have f (j : Int) (l : -2≤j) (u : j≤0) :
      step (Growth.replace (rowY x y b i) 2 v) j=bit (25+j) := by
    rw [step,Growth.replace,if_neg (by omega),Growth.replace,if_neg (by omega),
      Growth.replace,if_neg (by omega),e _ (by omega) (by omega),e _ (by omega) (by omega),
      e _ (by omega) (by omega),show (129:Int)+(j-1)=129+j-1 by omega,
      show (129:Int)+(j+1)=129+j+1 by omega,Queue.Flare.tick]
    apply Queue.Flare.same
    omega
  have d : step (Growth.replace (rowY x y b i) 2 v) 1=(!v) := by
    obtain ⟨m,n,_⟩ := probe a g b
    simp [step,Growth.replace,localRule,m,n]
  rw [Stop.fires,Queue.Flare.lit,f _ (by decide) (by decide),f _ (by decide) (by decide),
    f _ (by decide) (by decide),d]
  cases v <;> decide

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Dual
