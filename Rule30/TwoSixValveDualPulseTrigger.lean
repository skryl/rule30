import Rule30.TwoSixValveDualPulseResult

/-!
One tick of lead without knowing the decision date. The external
observer can predict the six requested cells from their three-site
neighborhoods. The trailing phase detector uses only the present
and past. No sample of the selected branch wire enters this trigger.
-/
namespace Rule30.Two.Six.Valve.Dual.Pulse
open Arithmetic (Tape)
open Ray.Field (Board Calibrated)
open Ray (Table)
open Track (Line Port First Machine)

def localBit (x : Row) (j : Int) := localRule (x j) (x (j+1)) (x (j+2))

def trigger (X : History) (z : Line) (u : Port) (goal : Tape) (k : Nat) :=
  Track.pulse (fun t => X t (z.sites (u.width-1))) u.ref (k+1) &&
    decide (∀ j : Fin 6, localBit (X k) (z.sites (u.width+j.val))=goal j.val)

variable {X Y : History} {s : Board} {u : Port} {z : Line}
variable {k t i b lag value : Nat} {goal : Tape}

theorem causal (p : ∀ t, t≤k → X t (z.sites (u.width-1))=Y t (z.sites (u.width-1)))
    (q : ∀ j : Fin 6, ∀ a : Nat, a≤2 →
      X k (z.sites (u.width+j.val)+↑a)=Y k (z.sites (u.width+j.val)+↑a)) :
    trigger X z u goal k=trigger Y z u goal k := by
  have e : Track.pulse (fun t => X t (z.sites (u.width-1))) u.ref (k+1)=
      Track.pulse (fun t => Y t (z.sites (u.width-1))) u.ref (k+1) :=
    Track.causal _ (fun _ _ l => p _ (by omega))
  have f (j : Fin 6) : localBit (X k) (z.sites (u.width+j.val))=
      localBit (Y k) (z.sites (u.width+j.val)) := by
    have a := q j 0 (by decide)
    have c := q j 1 (by decide)
    have d := q j 2 (by decide)
    simp only [Int.natCast_zero,Int.add_zero,Int.natCast_one,show (↑(2:Nat):Int)=2 by rfl] at a c d
    rw [localBit,localBit,a,c,d]
  simp only [trigger,e,f]

theorem one (x : Row) (k : Nat) (j : Int) :
    Ruler.frame x (k+1) j=localBit (Ruler.frame x k) j := by
  rw [Ruler.add]
  change Rule30.step (Ruler.frame x k) (j+1)=_
  rw [Rule30.step,show j+1-1=j by omega,show j+1+1=j+2 by omega]
  rfl

theorem predicts (s : Board) (z : Line) (u : Port) (goal : Tape) (k : Nat) :
    trigger (actual s) z u goal k=Track.check s z u 6 goal (k+1) := by
  rw [←standard]
  simp only [trigger,check,actual,one]

theorem ahead (a : 0<b) (e : First (Track.check s z u 6 goal) b t) :
    First (trigger (actual s) z u goal) (b-1) (t-1) := by
  have l := e.1
  refine ⟨by omega,?_,?_⟩
  · rw [predicts,show t-1+1=t by omega]
    exact e.2.1
  intro j f r
  rw [predicts]
  exact e.2.2 _ (by omega) (by omega)

theorem independent (h : Calibrated s) (f : Track.Found s (u.width+6) z)
    (a : 2+i<u.width) (l : k<t) :
    trigger (edit s (t-1) (z.sites i)) z u goal k=trigger (actual s) z u goal k := by
  apply causal
  · exact fun _ e => protected_tap (d:=1) h f a (by omega)
  intro j r m
  have y := gap h (show i≤u.width+j.val by omega)
  rw [f.taps h (by omega),f.taps h (by omega)]
  apply west
  omega

theorem early (h : Calibrated s) (f : Track.Found s (u.width+6) z)
    (a : 2+i<u.width) (l : 0<b) (e : First (Track.check s z u 6 goal) b t) :
    First (trigger (edit s (t-1) (z.sites i)) z u goal) (b-1) (t-1) := by
  have y := ahead l e
  have v := e.1
  refine ⟨y.1,?_,?_⟩
  · rw [independent h f a (by omega)]
    exact y.2.1
  intro k m n
  rw [independent h f a (by omega)]
  exact y.2.2 k m n

end Rule30.Two.Six.Valve.Dual.Pulse
