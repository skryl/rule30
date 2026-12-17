import Rule30.PentaTollSwiftWakeWestRank

/-!
A generated digit directly controls a neighboring physical cell to the
west. Both branches occur on the same orbit, with the same other two
operands. No external changes to the row or to its observation path
are needed. All deeper digits starting three levels up remain free.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.West
open Transit.Front
set_option Elab.async false
set_option maxHeartbeats 1200000

variable {x : Row} {r : Nat → Int}

def read (x : Row) (j : Int) (t : Nat) : Lane :=
  ⟨Ruler.frame x t (j-2),Ruler.frame x t (j-1),Ruler.frame x t j,
   Ruler.frame x t (j+1),Ruler.frame x t (j+2)⟩

theorem walk (h : Rays x 1 r) (i : Nat) :
    Walk (read x (r (i+1))) (span (i+1)) := by
  let j := r (i+1)
  refine ⟨⟨_,twice i⟩,h.flip _,fun t => (h.shift _ t).2 _ (by omega),
    fun t => (h.shift _ t).2 _ (by omega),?_,?_,fun t => tick x j t,?_⟩
  · intro t
    dsimp only [read]
    rw [tick,control,show r (i+1)-2+1=r (i+1)-1 by omega,
      show r (i+1)-2+2=r (i+1) by omega]
  · intro t
    dsimp only [read]
    rw [tick,control,show r (i+1)-1+1=r (i+1) by omega,
      show r (i+1)-1+2=r (i+1)+1 by omega]
  intro t a b
  dsimp only [read] at *
  rw [tick,control,show r (i+1)+1+1=r (i+1)+2 by omega,a,b]
  rfl

/-- The three inputs, followed by the actual value at the middle site
one tick later. Coordinates here are in the original stationary frame. -/
def Branch (x : Row) (j : Int) (t : Nat) (w y : Bool) :=
  run x t (j+↑t-2)=w ∧ run x t (j+↑t-1)=false ∧ run x t (j+↑t)=y ∧
  run x (t+1) (j+↑t-1)=(w ^^ y)

theorem action {w y : Bool} {j : Int} {t : Nat}
    (a : Ruler.frame x t (j-2)=w) (b : Ruler.frame x t (j-1)=false)
    (c : Ruler.frame x t j=y) : Branch x j t w y := by
  have d := tick x (j-2) t
  rw [control,show j-2+1=j-1 by omega,show j-2+2=j by omega,a,b,c] at d
  unfold Ruler.frame at a b c d
  rw [show j-2+↑(t+1)=j+↑t-1 by omega,Bool.false_or] at d
  rw [show j-2+↑t=j+↑t-2 by omega] at a
  rw [show j-1+↑t=j+↑t-1 by omega] at b
  exact ⟨a,b,c,d⟩

theorem branch (h : Rays x 1 r) (i : Nat) :
    ∃ w : Bool,∀ y : Bool,∀ n lower : Nat,∀ z : Arithmetic.Tape,
    ∃ u,lower≤u ∧ Branch x (r (i+1)) u w y ∧
      ∀ k,k<n → Ruler.frame x u (r (i+4+k))=z k := by
  obtain ⟨w,p⟩ := (walk h i).branch
  refine ⟨w,fun y n L z => ?_⟩
  obtain ⟨t,a,b,c⟩ := p y
  let m := find x 1 r (i+4) t z n+2^n*L
  let u := t+1*2^(i+4)*m
  have eq (j : Int) (l : r (i+1)-2≤j) : Ruler.frame x u j=Ruler.frame x t j := by
    apply h.right
    have a : r (i+2)<r (i+1) := h.lower (i+1)
    have b : r (i+3)<r (i+2) := h.lower (i+2)
    have c : r (i+4)<r (i+3) := h.lower (i+3)
    omega
  have v : L≤m := by
    have := Nat.le_mul_of_pos_left L (Nat.two_pow_pos n)
    unfold m
    omega
  have len : m≤1*2^(i+4)*m := Nat.le_mul_of_pos_left _ (by simp [Nat.two_pow_pos])
  refine ⟨u,by unfold u;omega,?_,h.appears (i+4) t n L z⟩
  exact action ((eq _ (by omega)).trans a) ((eq _ (by omega)).trans b)
    ((eq _ (by omega)).trans c)

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.West
