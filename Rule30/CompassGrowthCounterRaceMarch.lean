import Rule30.CompassGrowthCounterRaceCode

/-!
All natural inputs. The ordinary Race detector handles Y≤X.
For X<Y, scale both independent launch distances by three.
After the stationary tests an eastbound reader samples the
same upper field once per unit of the positive remainder.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.March
open Stop (detector)
open Center.Reverse (word short)

def input (x y : Nat) := Growth.input (3*x) (3*y)
def physical (x y : Nat) := seed (3*x) (3*y)
def testY (i : Nat) := 858*i+25
def testX (i : Nat) := 858*i+52
def scan (x i : Nat) := 858*x+286*i+29
def offset (i : Nat) := 286*i-23
def tap (i : Nat) : Int := 286*↑i

variable {x y i t : Nat}

theorem encoded (x y : Nat) : code.row (input x y)=physical x y := Race.encoded _ _

theorem splitAt (x y u v : Nat) (j : Int) :
    (j<0 → code.row (input x y) j=code.row (input x v) j) ∧
    (0≤j → code.row (input x y) j=code.row (input u y) j) :=
  separate _ _ _ _ _

theorem trace (h : y≤x) :
    detector.fires (run (physical x y) (testY y+1)) ∧
    ∀t<testY y+1,¬detector.fires (run (physical x y) t) := by
  rw [show testY y+1=due (3*y) by unfold testY due;omega]
  exact wins (by omega)

theorem never (h : x<y) : ¬detector.eventually (physical x y) := quiet (by omega)

theorem silent (l : t≤testY y) : ¬detector.fires (run (physical x y) t) :=
  safe (by unfold due;unfold testY at l;omega)

theorem y_sample (a : i≤x) (b : i≤y) :
    run (physical x y) (testY i) 2=decide (i≠y) := by
  have e := (yRead (by omega : 3*i≤3*x) (by omega : 3*i≤3*y)).2.2
  rw [probeY,show 286*(3*i)+25=testY i by unfold testY;omega,
    show decide (3*i≠3*y)=decide (i≠y) by rw [decide_eq_decide];omega] at e
  exact e

theorem x_sample (a : i≤x) (b : i<y) :
    run (physical x y) (testX i) 4=decide (i≠x) := by
  have e := (xRead (by omega : 3*i≤3*x) (by omega : 3*i<3*y)).2.2
  rw [probeX,show 286*(3*i)+52=testX i by unfold testX;omega,
    show decide (3*i≠3*x)=decide (i≠x) by rw [decide_eq_decide];omega] at e
  exact e

theorem first_credit (h : x<y) : run (physical x y) (testX x+1) 3=false := by
  have e := (xGate (Nat.le_refl (3*x)) (by omega : 3*x<3*y)).1
  rw [outputX,probeX,show 286*(3*x)+52=testX x by unfold testX;omega,
    decide_eq_false (by simp)] at e
  exact e

private theorem wave (l : x+i≤y) :
    let z := run (upper (3*y)) (858*x+286*i+28)
    z (tap i-1)=false ∧ z (tap i)=false ∧ z (tap i+1)=decide (x+i=y) := by
  dsimp only
  by_cases e : x+i=y
  · subst y
    have a := ((incoming (3*(x+i))).run (858*x+286*i+28)).2
    unfold Queue.Flare.center Queue.Flare.site at a
    rw [show (18+(858*x+286*i+28))%26=20 by omega,
      show (9:Int)+13*↑(11*(3*(x+i))+1:Nat)-↑((18+(858*x+286*i+28))/2:Nat)=
        tap i-1 by unfold tap;omega] at a
    have g := (by decide +kernel : ∀ u : Fin 32,(Queue.Flare.flight 20).testBit u.val=true →
      u.val.testBit 0=false ∧ u.val.testBit 1=false ∧ u.val.testBit 2=true)
      ⟨word _ _ 5,short ..⟩ a
    dsimp only at g
    rw [Center.word_bit _ _ (by decide),Center.word_bit _ _ (by decide),
      Center.word_bit _ _ (by decide),show tap i-1+↑(0:Nat)=tap i-1 by omega,
      show tap i-1+↑(1:Nat)=tap i by omega,show tap i-1+↑(2:Nat)=tap i+1 by omega] at g
    rw [decide_eq_true rfl]
    exact g
  have f (d : Int) (h : d≤1) :
      run (upper (3*y)) (858*x+286*i+28) (tap i+d)=Queue.Flare.bit (103+d) := by
    rw [before _ _ (by unfold tap head;omega),periodic]
    exact Queue.Flare.same (by unfold tap;omega)
  rw [show tap i-1=tap i+(-1) by omega,f _ (by decide),
    show run (upper (3*y)) (858*x+286*i+28) (tap i)=_ by simpa using f 0 (by decide),
    f _ (by decide),decide_eq_false e]
  decide

theorem debit (l : x+i≤y) :
    run (physical x y) (scan x i) (tap i)=decide (x+i=y) := by
  obtain ⟨a,b,c⟩ := wave l
  rw [physical,above _ _ _ (by unfold tap right scan change;omega),
    show scan x i=858*x+286*i+28+1 by unfold scan;omega,run,step,a,b,c]
  simp [localRule]

theorem credit (l : x+i<y) :
    run (physical x y) (scan x i+1) (tap i+1)=true := by
  have f : run (physical x y) (scan x i) (tap i+1)=true := by
    rw [physical,above _ _ _ (by unfold tap right scan change;omega),
      before _ _ (by unfold tap head scan;omega),periodic,
      Queue.Flare.same (j:=0) (by unfold tap scan;omega)]
    decide
  rw [run,step,Int.add_sub_cancel,debit (by omega : x+i≤y),decide_eq_false (by omega),f]
  simp [localRule]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.March
