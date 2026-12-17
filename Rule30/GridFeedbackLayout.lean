import Rule30.GridFeedbackLimit

/-!
Program choice changes at most sites -48 through -69.
The five data inputs are actual single cells. In particular the
two routing comparisons make a single edit at installation.
-/
namespace Rule30.Grid.Feedback.Chain
open Logic (Ternary)
open Wire (Digits)

theorem shared (g k : Ternary) (h : Five) (w : Digits) (j : Int)
    (l : -48<j ∨ j< -69) : row g h w j=row k h w j := by
  rcases l with a|b
  · rw [installed,installed]
    have e : Product.Same (Logic.tape table 65 (lane g h) 0 w)
        (Logic.tape table 65 (lane k h) 0 w) 39 := by
      intro i p
      by_cases f : i=0
      · simp [Logic.tape,f]
      simp only [Logic.tape,if_neg f,if_pos (show i≤65 by omega),
        table,if_pos (show i-1<38 by omega),Logic.fill_bit]
    apply Product.initial_prefix 0 (Logic.packet 0) e
    rw [show Wire.Stream.beginTime 0=9 from rfl]
    omega
  let i := (-49-j).toNat
  have f : j= -(49+↑i:Int) := by unfold i;omega
  have u : ¬i<21 := by unfold i;omega
  rw [row,row,f,literal,literal,stream,stream,if_neg u,if_neg u]

theorem isolated (g : Ternary) (h : Five) (w : Digits) (i : Fin 5) (j : Int) :
    row g (changed h i) w j=if j= -70-↑i.val then !row g h w j else row g h w j := by
  by_cases l : -49<j
  · rw [if_neg (show j≠ -70-↑i.val by omega)]
    exact same (header g) 0 (i:=0) (w:=stream g (changed h i) w) (v:=stream g h w)
      (by intro a b;omega) j (by omega)
  let p := (-49-j).toNat
  have f : j= -(49+↑p:Int) := by unfold p;omega
  by_cases e : j= -70-↑i.val
  · rw [if_pos e,e,actual,actual]
    exact (flipped h i i).trans (by simp [bit])
  rw [if_neg e,row,row,f,literal,literal,wire,Wire.Head.flip,if_neg (by omega)]

def inversion (g : Ternary) (h : Five) (w : Digits) :=
  run (row g h w) 75 1 ^^ run (row g h w) 77 3

/-- Across all eight settings of x, y and r, with the target
digits and tail fixed, the third carry is inverted three times. -/
theorem third (g : Ternary) (h : Five) (w : Digits) :
    let count := fun a => (inversion g a w).toNat+(inversion g (changed a 3) w).toNat
    count h+count (changed h 0)+count (changed h 1)+count (changed (changed h 0) 1)=3 := by
  have a (i : Five) : stream g (changed i 0) w=Wire.Head.flip (stream g i w) 21 :=
    wire g i w 0
  have b (i : Five) : stream g (changed i 1) w=Wire.Head.flip (stream g i w) 22 :=
    wire g i w 1
  have c (i : Five) : stream g (changed i 3) w=Wire.Head.flip (stream g i w) 24 :=
    wire g i w 3
  have e := three_of_eight (header g) 0 (stream g h w) 10
  simp only [sumFour,show 2*10+1=21 by decide,show 2*10+4=24 by decide,
    show 21+1=22 by decide,←a,←b,←c] at e
  exact e

end Rule30.Grid.Feedback.Chain
