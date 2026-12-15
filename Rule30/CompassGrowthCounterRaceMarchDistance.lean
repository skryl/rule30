import Rule30.CompassGrowthCounterRaceMarchWalker

/-!
The first outward journey lasts 286q ticks.
The reader then travels twice that long west, meeting
the walker 286q sites west of the origin. During later
rounds, after returning east, it meets the walker 572q
sites west. These distances follow from the local gait.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.March

def units (first : Bool) (q : Nat) := if first then q else 2*q
def cost (first : Bool) := if first then 572 else 286
def spent (first : Bool) (i : Nat) := if first then 572*i else 286*i

def outward (t : Nat) : Place := ⟨↑t,travel 0 t⟩
def west (first : Bool) (q t : Nat) : Place :=
  ⟨(if first then 286*(q:Int) else 0)-↑t,
    travel (if first then 0 else 286*q) (286*q+t)⟩
def east (q t : Nat) : Place := ⟨-286*(q:Int)+↑t,waiting (286*q) 22 (13+t)⟩

def caught (p : Place) := decide (p.reader=p.scout.site)

theorem total (first : Bool) (q : Nat) : spent first (units first q)=572*q := by
  cases first <;> dsimp [spent,units] <;> omega

theorem each (first : Bool) (i : Nat) :
    spent first i+cost first=spent first (i+1) := by cases first <;> dsimp [spent,cost] <;> omega

theorem released : steps .east (prepare dock .start) 1=outward 1 := rfl

theorem out (t k : Nat) : steps .east (outward t) k=outward (t+k) := by
  rw [outward,progress,outward,address,Int.natCast_add]

theorem turn (q : Nat) : outward (286*q)=west true q 0 := by
  simp [outward,west]

theorem left (first : Bool) (q t k : Nat) :
    steps .west (west first q t) k=west first q (t+k) := by
  rw [west,progress,west,address,Nat.add_assoc]
  congr 1
  omega

theorem meeting (first : Bool) (q t : Nat) :
    caught (west first q t)=decide (t=572*q ∨ t=572*q+1) := by
  cases first <;> dsimp [caught,west,travel,ceil3] <;> rw [decide_eq_decide] <;> omega

theorem met (first : Bool) (q i : Nat) :
    caught (west first q (spent first i))=decide (i=units first q) := by
  rw [meeting,decide_eq_decide]
  cases first <;> dsimp [spent,units] <;> omega

theorem paused (first : Bool) (q : Nat) :
    steps .hold (prepare (west first q (572*q)) .rest) 13=east (units first q) 0 := by
  have g : (west first q (572*q)).reader=(west first q (572*q)).scout.site :=
    of_decide_eq_true ((meeting first q _).trans (decide_eq_true (.inl rfl)))
  have e : (west first q (572*q)).reader= -↑(286*units first q : Nat) := by
    cases first <;> dsimp [units,west] <;> omega
  unfold prepare
  rw [if_pos g,e]
  change steps .hold ⟨_,waiting (286*units first q) 22 0⟩ 13=_
  rw [progressWait _ _ _ _ _ _ (by omega),east,address]
  congr 1
  omega

theorem rightward (q t k : Nat) :
    steps .east (east q t) k=east q (t+k) := by
  rw [east,progressWait _ _ _ _ _ _ (by omega),east,address,Nat.add_assoc]
  congr 1
  omega

theorem eastSite (q i : Nat) : (east q (286*i)).reader+8=pin q i := by
  dsimp [east,pin];omega

theorem eastNext (q i : Nat) : (east q (286*i+1)).reader+8=pin q i+1 := by
  dsimp [east,pin];omega

theorem home (q : Nat) : steps .hold (east q (286*q)) 9=west false q 0 := by
  rw [east,progressWait _ _ _ _ _ _ (by omega),west,address,waiting,if_neg (by omega)]
  rw [show 13+286*q+9-22=286*q+0 by omega]
  simp [Int.neg_mul]
  omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.March
