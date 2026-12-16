import Rule30.PentaInputRailEnd

/-! One positive feedback connection. A branch from source block b
at site -18b-1 reaches its contact at block 3b+δ. The west and east
halves share geometry across all input lengths. A finite reflector
depends on the length. -/
namespace Rule30.Penta.Slant.Difference.Input.Fold
set_option Elab.async false

structure Arc where
  line : Line
  delta : Nat

def Valid (g : Arc) := g.line.phase<g.line.size ∧ 0<g.delta
def delay (g : Arc) := 21*g.delta-8
def target (g : Arc) (j : Nat) := 3*g.line.block j+g.delta
def origin (g : Arc) (b : Nat) : Int := ↑(delay g)+24*↑b
def endPin (m : Nat) : Int := -18*↑m

/-- The shift index decreases by one each tick. The upper branch
moves 18 sites per 24 ticks. The lower branch is ballistic. -/
def site (d : Nat) (n : Int) : Int :=
  if ↑d≤n then -1-3*(n-↑d)/4 else -1+min n (↑d-n)
def slot (d : Nat) (n : Int) : Nat :=
  if ↑d≤n then if (n-↑d)%4=0 then 0 else 1 else if ↑d<2*n then 0 else 2
def tap (d : Nat) (n : Int) := ↑d≤n ∧ (n-↑d)%24=0
instance (d : Nat) (n : Int) : Decidable (tap d n) := by unfold tap;infer_instance

theorem speed (d : Nat) (n : Int) :
    site d n-1≤site d (n-1) ∧ site d (n-1)≤site d n+1 := by
  unfold site; split <;> split <;> omega

theorem bounded (d : Nat) (n : Int) : slot d n<3 := by
  unfold slot;split <;> split <;> omega

theorem capacity (d : Nat) {n m : Int}
    (a : site d n=site d m) (b : slot d n=slot d m) : n=m := by
  unfold slot at b
  unfold site at a
  by_cases u : ↑d≤n <;> by_cases v : ↑d≤m <;>
    simp only [u,v,if_true,if_false] at a b
  · have rem (i : Int) : i%4=0 ∨ i%4=1 ∨ i%4=2 ∨ i%4=3 := by omega
    split at b <;> split at b
    · omega
    · contradiction
    · contradiction
    rcases rem (n-↑d) with w|w|w|w <;> rcases rem (m-↑d) with z|z|z|z <;> omega
  · split at b <;> split at b <;> omega
  · split at b <;> split at b <;> omega
  split at b <;> split at b <;> omega

theorem entrance (g : Arc) (b : Nat) (n : Int) :
    tap (delay g) n ∧ site (delay g) n= -18*↑b-1 ↔ n=origin g b := by
  unfold tap site origin
  split <;> omega

theorem start (g : Arc) (j : Nat) :
    site (delay g) (origin g (g.line.block j))=g.line.source j :=
  ((entrance g _ _).mpr rfl).2

theorem arrival (d m : Nat) : site d (endPin m)=Lab.site m := by
  unfold endPin site Lab.site
  split <;> omega

theorem duration {g : Arc} (v : Valid g) (j : Nat) :
    ↑(g.line.send j)+origin g (g.line.block j)=21*↑(target g j) ∧
    g.line.send j<39*target g j := by
  have := v.2
  unfold target Line.send origin delay
  omega

theorem turn {g : Arc} (v : Valid g) (j : Nat) :
    g.line.send j+24*g.line.block j+delay g+18*target g j=39*target g j := by
  have := (duration v j).1
  unfold origin at this
  omega

end Rule30.Penta.Slant.Difference.Input.Fold
