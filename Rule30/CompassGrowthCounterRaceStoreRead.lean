import Rule30.CompassGrowthCounterRaceStoreOrigin

/-!
The DEC X receiver sees a finite suffix [6,cap] of the current
row. Any amount of blank padding beyond the last one is allowed.
There is no time, previous flag, counter value or pass supplied.
A single entry gives the test. A bounded scan recovers the full
register.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store

def trim (w : Row) (cap : Int) : Int :=
  cap-↑(seek (fun j => w (cap-↑j)) cap.toNat 0)

def token (p : Nat) (w : Row) (cap : Int) (j : Nat) :=
  let b := trim w cap
  entry p w b (digit w b) (cursor w b) j

def zeroX (p : Nat) (w : Row) (cap : Int) := !token p w cap 0

def amount (p : Nat) (w : Row) (cap : Int) :=
  seek (fun j => !token p w cap j) cap.toNat 0

variable {p s m y i j : Nat} {prev : Option (Fin 13)} {z : Row} {cap : Int}

theorem top (a : Pass p s m y prev z) (t : Nat) : run z t (edge p+↑t)=true := by
  induction t with
  | zero => simpa [run] using a.top
  | succ t ih =>
    rw [run,step,show edge p+↑(t+1:Nat)-1=edge p+↑t by omega,ih,
      a.high.after t _ (by omega),a.high.after t _ (by omega)]
    rfl

theorem trimmed (a : Pass p s m y prev z) {t : Nat} (g : edge p+↑t≤cap) :
    trim (run z t) cap=edge p+↑t := by
  let k := (cap-(edge p+↑t)).toNat
  have u : 0≤edge p := by unfold edge head;omega
  have f : cap-↑k=edge p+↑t := by dsimp [k];omega
  rw [trim,found (v:=k) (by omega) (by omega) (by rw [f,top a])
    (fun j _ h => a.high.after _ _ (by omega))]
  exact f

theorem get (a : Pass p s m y prev z) (h : 0<y) (q : hit (phase y)=false)
    (e : i+j≤y/13) (g : edge p+↑(date p m y i)≤cap) :
    token p (run z (date p m y i)) cap j=decide (j<y/13-i) := by
  unfold token
  rw [trimmed a g]
  dsimp only
  rw [atDigit a h q (by omega),atCursor a h q (by omega),entered a e]

theorem paid (a : Pass p s m y prev z) (h : 0<y) (q : hit (phase y)=false)
    (e : i≤y/13) (g : edge p+↑(date p m y i)≤cap) :
    zeroX p (run z (date p m y i)) cap=decide (i=y/13) := by
  rw [zeroX,get a h q (by omega) g]
  by_cases l : i=y/13
  · simp [l]
  rw [decide_eq_true (by omega),decide_eq_false l];rfl

theorem balance (a : Pass p s m y prev z) (h : 0<y) (q : hit (phase y)=false)
    (e : i≤y/13) (g : edge p+↑(date p m y i)≤cap) :
    amount p (run z (date p m y i)) cap=y/13-i := by
  apply found (by omega) (by unfold edge head date visit refill at g;omega)
  · rw [get a h q (by omega) g,decide_eq_false (by omega)];rfl
  intro j _ b
  rw [get a h q (by omega) g,decide_eq_true b];rfl

def fromStore (p x i : Nat) (w : Row) (cap : Int) :=
  if zeroX p w cap then drain p x 0 else give p x i

theorem chooseStore (a : Pass p s m y prev z) (h : 0<y) (q : hit (phase y)=false)
    (e : i≤y/13) (g : edge p+↑(date p m y i)≤cap) :
    Two.step (program p) (back p (y/13) i)=
      fromStore p (y/13) i (run z (date p m y i)) cap := by
  simp only [back_step _ _ _ e,fromStore,paid a h q e g,decide_eq_true_eq]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store
