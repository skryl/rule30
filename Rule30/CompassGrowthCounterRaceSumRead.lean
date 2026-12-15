import Rule30.CompassGrowthCounterRaceSumMark

/-!
Find the current cursor and accumulated residue from the most
recent Y-zero mark. Obtain both registers without an external
clock, supplied positions or previous remainder.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum
variable {p s m y i : Nat} {prev : Option (Fin 13)} {z : Row}

theorem near (a : Pass p s m y prev z) (i : Nat) :
    scan (run z (date p m y i)) (edge p+↑(date p m y i)) (dist y i)=true := by
  have e : visit p (m+y)+1+(11*dist y i-1)=date p m y i := by
    unfold dist date visit refill
    omega
  rw [scan,bitAt,read a.high e,a.marker];rfl

theorem far (a : Pass p s m y prev z) (q : hit (phase y)=false)
    (e : i≤y/13) (k : Nat) (l : 1≤k) (u : k<dist y i) :
    scan (run z (date p m y i)) (edge p+↑(date p m y i)) k=false := by
  let n := refill m y+13*i-k
  have g : m+y<n := by unfold dist at u;dsimp [n,refill];omega
  have b : n<origin m y := by dsimp [n,origin,delay,lastX];split <;> omega
  have f : visit p n+1+(11*k-1)=date p m y i := by
    dsimp [n,date,visit] at *
    omega
  rw [scan,bitAt,read a.high f,a.later q g b]
  rfl

theorem find (a : Pass p s m y prev z) (q : hit (phase y)=false)
    (e : i≤y/13) :
    locate (run z (date p m y i)) (edge p+↑(date p m y i))=dist y i := by
  exact found (by unfold dist;omega) (by unfold dist edge head date visit refill;omega)
    (near a i) (far a q e)

theorem atCursor (a : Pass p s m y prev z) (q : hit (phase y)=false)
    (e : i≤y/13) :
    cursor (run z (date p m y i)) (edge p+↑(date p m y i))=i := by
  rw [cursor,find a q e,dist]
  omega

theorem atDigit (a : Pass p s m y prev z) (q : hit (phase y)=false)
    (e : i≤y/13) :
    digit (run z (date p m y i)) (edge p+↑(date p m y i))=phase y := by
  rw [digit,atCursor a q e,find a q e,dist]
  apply Fin.ext
  dsimp [phase];omega

def token (p : Nat) (w : Row) (cap : Int) (j : Nat) :=
  let b := trim w cap
  entry p w b (digit w b) (cursor w b) j

def zeroX (p : Nat) (w : Row) (cap : Int) := !token p w cap 0

def amount (p : Nat) (w : Row) (cap : Int) :=
  seek (fun j => !token p w cap j) cap.toNat 0

variable {j : Nat} {cap : Int}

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

theorem get (a : Pass p s m y prev z) (q : hit (phase y)=false)
    (e : i+j≤y/13) (g : edge p+↑(date p m y i)≤cap) :
    token p (run z (date p m y i)) cap j=decide (j<y/13-i) := by
  unfold token
  rw [trimmed a g]
  dsimp only
  rw [atDigit a q (by omega),atCursor a q (by omega),entered a e]

theorem paid (a : Pass p s m y prev z) (q : hit (phase y)=false)
    (e : i≤y/13) (g : edge p+↑(date p m y i)≤cap) :
    zeroX p (run z (date p m y i)) cap=decide (i=y/13) := by
  rw [zeroX,get a q (by omega) g]
  by_cases l : i=y/13
  · simp [l]
  rw [decide_eq_true (by omega),decide_eq_false l];rfl

theorem balance (a : Pass p s m y prev z) (q : hit (phase y)=false)
    (e : i≤y/13) (g : edge p+↑(date p m y i)≤cap) :
    amount p (run z (date p m y i)) cap=y/13-i := by
  apply found (by omega) (by unfold edge head date visit refill at g;omega)
  · rw [get a q (by omega) g,decide_eq_false (by omega)];rfl
  intro j _ b
  rw [get a q (by omega) g,decide_eq_true b];rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum
