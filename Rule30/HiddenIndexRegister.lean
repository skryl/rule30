import Rule30.HiddenIndexAlarm

/-!
At the end of the two-tick selection, the addressed bit controls
the existence of indefinitely many moving digits. All trajectories
here start from the same single high address mark on the stored tape.
-/
namespace Rule30.HiddenIndex
open HiddenTile HiddenTile.Relay HiddenSpark
open Ruler (frame)

noncomputable def tap (f : Data) (k i : Nat) := address (earlier f k) i+390*↑k

theorem register (f : Data) (k : Nat) (h : f k=true) (i : Nat) :
    Digit (run (ask f k) 2) (period i) (tap f k i) := by
  rw [select,load,h,tap,show (390*↑k:Int)=10*↑(39*k:Nat) by omega]
  exact translate (grows ..) _

theorem frozen (f : Data) (k : Nat) (h : f k=false) (n : Nat) :
    frame (run (ask f k) 2) (17*n)=run (ask f k) 2 := by
  rw [select,load,h]
  funext j
  rw [motion,rest rfl]
  rfl

theorem live (f : Data) (k : Nat) :
    Rises (run (ask f k) 2) ↔ f k=true := by
  constructor
  · intro u
    obtain ⟨j,v⟩ := u 0
    cases e : f k
    · have g := v.edge.1
      rw [show period 0=17*4 by decide,frozen f k e] at g
      exact False.elim (g rfl)
    rfl
  exact fun e n => ⟨_,register f k e n⟩

theorem allWords (f : Data) (k : Nat) (h : f k=true) (n : Nat) (v : Data) :
    ∃ q : Nat, q<2^n ∧ ∀ d i : Nat, i<n →
      let t := 68*(q+2^n*d)
      run (ask f k) (2+t) (tap f k i+↑t)=v i := by
  let digits : Ruler.Tapped.Flow.Bits :=
    fun j i => frame (run (ask f k) 2) (68*j) (tap f k i)
  have p : Ruler.Tapped.Flow.Digital digits := by
    intro i m
    unfold digits
    rw [Nat.mul_add]
    exact (register f k h i).flip _
  obtain ⟨q,l,e⟩ := Transit.Lag.assign p n v
  refine ⟨q,l,fun d i g => ?_⟩
  dsimp only
  rw [run_add]
  exact e d i g

end Rule30.HiddenIndex
