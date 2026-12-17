import Rule30.Cascade
import Rule30.HiddenTileRestartInverse

/-!
Translate a loaded row west by whole periods of its moving leading
block. At the last crossing the entire original row is present. At
every earlier and later crossing the same finite leading block is
present, independent of the far western part of the preparation.
-/
namespace Rule30.Quad.Command.BobbinStation.Flight
open HiddenTile.Restart (Past under realized)
set_option Elab.async false

def Blank (x : Row) (b : Int) := ∀ i, b<i → x i=false
def span (m k : Nat) := k*2^m
def launch (y : Row) (b : Int) (d : Nat) : Row := fun i =>
  if i<b+1-↑d then under (fun _ => 0) (b+1) d y i else false

variable {x y : Row} {a b : Int} {m k d : Nat}

theorem Blank.later (h : Blank x b) (t : Nat) : Blank (run x t) (b+↑t) := by
  intro i hi
  have e := Cascade.ahead x b h t (b+↑t-i) (by omega)
  rwa [Cascade.frame,show b+↑t-(b+↑t-i)=i by omega] at e

theorem clear (y : Row) (b : Int) (d : Nat) : Blank (launch y b d) (b-↑d) := by
  intro i hi
  rw [launch,if_neg (by omega)]

theorem quiet (h : Past y a) (l : a≤b+1) (d : Nat) :
    Past (launch y b d) (a-4*↑d) := by
  intro i hi
  rw [launch,if_pos (by omega)]
  exact h.underneath l _ d i hi

theorem arrival (h : Blank y b) (d : Nat) : run (launch y b d) d=y := by
  have f := clear y b d
  funext i
  by_cases left : i<b+1
  · have r : run (launch y b d) (0+d) i=y i := by
      apply realized (c:=fun _ => 0) (j:=b+1) _ _ _ left
      · intro v hv
        rw [run,launch,if_pos hv]
      intro r _ j _
      rw [Ruler.frame,(f.later (0+r)) _ (by omega)]
      simp
    simpa using r
  rw [f.later d _ (by omega),h _ (by omega)]

theorem copies (h : Blank x b) (m k t : Nat) (i : Int) (lo : b+↑t-i<↑m) :
    run x (span m k+t) (i+↑(span m k))=run x t i := by
  induction k with
  | zero => simp [span]
  | succ k ih =>
    have c := Cascade.prefix_period x b h m (span m k+t) (b+↑t-i) lo
    rw [Cascade.frame,Cascade.frame] at c
    rw [show span m (k+1)=span m k+2^m by rw [span,span,Nat.succ_mul],
      show span m k+2^m+t=span m k+t+2^m by omega]
    rw [show b+↑(span m k+t+2^m:Nat)-(b+↑t-i)=i+↑(span m k+2^m:Nat) by omega,
        show b+↑(span m k+t:Nat)-(b+↑t-i)=i+↑(span m k) by omega] at c
    exact c.trans ih

def site (m n k : Nat) (i : Int) := i-↑(span m n)+↑(span m k)

/-- The same leading block occurs in all copies, even those reached
after the designated crossing of the stationary detector. -/
theorem replay (h : Blank y b) (m n k t : Nat) (i : Int) (lo : b+↑t-i<↑m) :
    run (launch y b (span m n)) (span m k+t) (site m n k i)=run y t i := by
  have r := clear y b (span m n)
  rw [site,copies r _ _ _ _ (by omega)]
  have w := copies r m n t (i-↑(span m n)) (by omega)
  rw [run_add,arrival h,show i-↑(span m n)+↑(span m n)=i by omega] at w
  exact w.symm

end Rule30.Quad.Command.BobbinStation.Flight
