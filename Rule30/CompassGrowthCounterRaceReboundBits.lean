import Rule30.CompassGrowthCounterRaceRebound

/-!
All Y zero tests are raw. Each third successful debit writes
the bit that authorizes an X credit one ordinary tick later.
The selected moving phase also admits a one-site legal cut.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound
open Center.Reverse (word short)
open Queue.Flare (bit flight)

variable {m i : Nat} {z : Row}

theorem Front.first (a : Front m 25 z) : z 2=decide (m≠0) := by
  by_cases e : m=0
  · subst m
    have g := (by decide +kernel : ∀w : Fin 32,(flight 17).testBit w.val=true →
      w.val.testBit 1=false) ⟨word _ _ 5,short ..⟩ a.2
    dsimp only at g
    rw [Center.word_bit _ _ (by decide)] at g
    exact g
  rw [a.stock _ (by omega),decide_eq_true e]
  decide

theorem Front.prefix (a : Front m (scan i) z) (b : i<m) (k : Int) (l : k≤3) :
    z (pin i+k)=bit (10+k) := by
  rw [a.stock _ (by unfold pin scan;omega)]
  apply Queue.Flare.same
  unfold pin scan
  omega

theorem Front.test (a : Front m (scan i) z) (b : i≤m) : z (pin i)=decide (i=m) := by
  by_cases e : i=m
  · subst i
    have g := a.2
    rw [show (18+scan m)%26=25 by unfold scan;omega] at g
    have v := (by decide +kernel : ∀w : Fin 32,(flight 25).testBit w.val=true →
      w.val.testBit 1=true) ⟨word _ _ 5,short ..⟩ g
    dsimp only at v
    rw [Center.word_bit _ _ (by decide),frontSite,
      show 13+429*(m:Int)-↑(scan m/2)+↑(1:Nat)=pin m by unfold scan pin;omega] at v
    rw [decide_eq_true rfl]
    exact v
  rw [show z (pin i)=bit 10 by simpa using a.prefix (by omega) 0 (by decide),decide_eq_false e]
  decide

theorem Front.paid (a : Front m (scan i) z) (b : i<m) :
    step z (pin i+1)=true ∧ ∀ v,step (Growth.replace z (pin i) v) (pin i+1)=(!v) := by
  have g : z (pin i+1)=true := by rw [a.prefix b _ (by decide)];decide
  have h := a.test (Nat.le_of_lt b)
  rw [decide_eq_false (Nat.ne_of_lt b)] at h
  simp [step,Growth.replace,h,g,localRule,show pin i+1≠pin i by omega]

def cut (z : Row) (i : Nat) := Growth.replace z (pin i) true

theorem Front.cut (a : Front m (scan i) z) (b : i<m) :
    Front i (scan i) (Rebound.cut z i) := by
  unfold Front Queue.Flare.Wave
  rw [frontSite,show 13+429*(i:Int)-↑(scan i/2)=pin i-1 by unfold scan pin;omega,
    show (18+scan i)%26=25 by unfold scan;omega]
  constructor
  · intro j l
    rw [Rebound.cut,Growth.replace,if_neg (by omega),a.stock _ (by unfold scan;unfold pin at l;omega)]
    apply Queue.Flare.same
    unfold Queue.Flare.phase scan pin
    omega
  have b0 : z (pin i-1)=true := by
    rw [show pin i-1=pin i+(-1) by omega,a.prefix b _ (by decide)]
    decide
  have b2 : z (pin i+1)=true := by rw [a.prefix b _ (by decide)];decide
  have b3 : z (pin i+2)=false := by rw [a.prefix b _ (by decide)];decide
  have b4 : z (pin i+3)=false := by rw [a.prefix b _ (by decide)];decide
  apply (by decide +kernel : ∀w : Fin 32,w.val.testBit 0=true → w.val.testBit 1=true →
    w.val.testBit 2=true → w.val.testBit 3=false → w.val.testBit 4=false →
      (flight 25).testBit w.val=true) ⟨word _ _ 5,short ..⟩
  all_goals dsimp only;rw [Center.word_bit _ _ (by decide),Rebound.cut,Growth.replace]
  · rw [if_neg (by omega),show pin i-1+↑(0:Nat)=pin i-1 by omega,b0]
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega),show pin i-1+↑(2:Nat)=pin i+1 by omega,b2]
  · rw [if_neg (by omega),show pin i-1+↑(3:Nat)=pin i+2 by omega,b3]
  · rw [if_neg (by omega),show pin i-1+↑(4:Nat)=pin i+3 by omega,b4]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound
