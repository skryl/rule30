import Rule30.GridRevisitPatch

/-!
On each aligned return, all rays strictly east of the chosen new
digit equal their initial values. The digit flips in the ordinary
run. Erasing just the original patch at that return would instead
leave that digit unchanged for the entire future. Each new digit
controls both choices of an actual neighboring update infinitely often.
-/
namespace Rule30.Grid.Revisit.Meter.Patch.Clock
open Ruler (frame)

variable {x : Row} {l r : Int} {p : Nat}

def erase (l r : Int) (y : Row) : Row := fun i => if l≤i ∧ i≤r then false else y i

theorem still {y : Row} {j : Int} (h : ∀k, j<k → y k=false) (t : Nat) :
    ∀k, j≤k → frame y t k=y k := by
  induction t with
  | zero => rw [Ruler.origin];exact fun _ _ => rfl
  | succ t ih =>
    intro k u
    rw [HiddenTile.advance,ih _ u,ih _ (by omega),ih _ (by omega),
        h (k+1) (by omega),h (k+2) (by omega)]
    simp [localRule]

theorem restored (c : Clock x l r p) (i n t : Nat) (j : Int) (u : c.ray i<j) :
    frame x (p*2^i*n+t) j=frame x t j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,show p*2^i*n+p*2^i+t=p*2^i*n+t+p*2^i by omega,
        ((c.digit i).shift _).2 _ u,ih]

theorem driven (c : Clock x l r p) (i n : Nat) :
    let j := c.ray i
    let y := frame x (p*2^i*n)
    frame y (p*2^i) j=(!y j) ∧
      ∀t, frame (erase l r y) t j=y j := by
  dsimp only
  rw [←Ruler.add,(c.digit i).flip]
  refine ⟨rfl,?_⟩
  have g := c.fresh i
  have a : ∀k,c.ray i<k → erase l r (frame x (p*2^i*n)) k=false := by
    intro k h
    rw [erase]
    split
    · rfl
    next q =>
      have b := c.restored i n 0 k h
      rw [Nat.add_zero,Ruler.origin] at b
      rw [b]
      rcases show k<l ∨ r<k by omega with u|u
      · exact c.west k u
      exact c.east k u
  intro t
  rw [still a t _ (by omega),erase,if_neg (by omega)]

theorem marker (c : Clock x l r p) : held x r := by
  intro t
  rw [still c.east t _ (by omega),c.high]

theorem contacts (c : Clock x l r p) (i t : Nat) (q : c.ray i+1<r) :
    let j := c.ray i
    ∃u, t≤u ∧ u≤t+(r-(j+1)).toNat ∧
      frame x u (j+1)=false ∧ frame x (u+p*2^i) (j+1)=false ∧
      writes x u (j-1)=frame x u j ∧
      writes x (u+p*2^i) (j-1)=(!frame x u j) := by
  obtain ⟨u,a,b,e⟩ := zero c.marker q t
  have z := ((c.digit i).shift u).2 (c.ray i+1) (by omega)
  refine ⟨u,a,b,e,z.trans e,?_,?_⟩
  · rw [rule,show c.ray i-1+1=c.ray i by omega,show c.ray i-1+2=c.ray i+1 by omega,e]
    simp
  rw [rule,show c.ray i-1+1=c.ray i by omega,show c.ray i-1+2=c.ray i+1 by omega,
      z,e,(c.digit i).flip]
  simp

end Rule30.Grid.Revisit.Meter.Patch.Clock
