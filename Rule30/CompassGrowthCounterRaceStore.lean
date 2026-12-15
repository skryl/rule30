import Rule30.CompassGrowthCounterRaceReaderRank

/-!
A readback from the current row. The observer receives a finite
crop ending in the right blank exterior. For age d the bit read at
site i uses only the suffix starting at i+d. Nothing to the left
of that moving ray can affect it.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store

def Blank (z : Row) (r : Int) := ∀ j>r,z j=false

def pair (z : Row) (r : Int) : Nat → Bool × Bool
  | 0 => (false,false)
  | k+1 =>
    let c := pair z r k
    (z (r-↑k) ^^ (c.1 || c.2), c.1)

def prior (z : Row) (r : Int) : Row := fun i => (pair z r (r-i).toNat).1
def old : Row → Int → Nat → Row
  | z, _, 0 => z
  | z, r, d+1 => old (prior z r) (r-1) d

variable {x z : Row} {r : Int} {t : Nat}

theorem Blank.after (h : Blank z r) (t : Nat) : Blank (run z t) (r+↑t) := by
  induction t with
  | zero => simpa [run] using h
  | succ t ih =>
    intro j u
    rw [run,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

theorem paired (h : Blank x (r-1)) (n : Nat) :
    pair (step x) r n=(x (r-↑n),x (r-↑n+1)) := by
  induction n with
  | zero => rw [pair,h _ (by omega),h _ (by omega)]
  | succ n ih =>
    rw [pair,ih,step,show r-↑(n+1:Nat)=r-↑n-1 by omega,Int.sub_add_cancel]
    simp [localRule]

theorem previous (h : Blank x (r-1)) : prior (step x) r=x := by
  funext j
  rw [prior,paired h]
  dsimp only
  by_cases e : j≤r
  · rw [show r-↑(r-j).toNat=j by omega]
  rw [h _ (by omega),h _ (by omega)]

theorem recover (h : Blank z r) (d : Nat) : old (run z d) (r+↑d) d=z := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [old,run,previous (by rw [show r+↑(d+1:Nat)-1=r+↑d by omega];exact h.after d),
      show r+↑(d+1:Nat)-1=r+↑d by omega,ih]

theorem read (h : Blank z r) {u d : Nat} (e : u+d=t) :
    old (run z t) (r+↑t) d=run z u := by
  subst t
  rw [run_add,show r+↑(u+d:Nat)=r+↑u+↑d by omega]
  exact recover (h.after u) d

theorem locality (x z : Row) (r : Int) (d : Nat) (j : Int)
    (e : ∀ i≥j+↑d,x i=z i) : old x r d j=old z r d j := by
  induction d generalizing x z r with
  | zero => exact e j (by omega)
  | succ d ih =>
    have f (n : Nat) (l : j+↑d≤r-↑n) : pair x r n=pair z r n := by
      induction n with
      | zero => rfl
      | succ n u =>
        rw [pair,pair,u (by omega),e _ (by omega)]
    rw [old,old]
    apply ih
    intro i l
    rw [prior,prior]
    by_cases h : i≤r
    · rw [f _ (by omega)]
    rw [show (r-i).toNat=0 by omega];rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store
