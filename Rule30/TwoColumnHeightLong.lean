import Rule30.TwoColumnHeightBand
import Rule30.TwoColumnRouteSharp

/-!
A four-label program that repeatedly converts one Y into one X.
At zero Y it spends the resulting X through repeated Y tests.
It witnesses the need for at least 6B stages on the common square.
-/
namespace Rule30.Two.Column.Path.Four
open Reach
open Ray (Table State Label)
open First (atStep)
variable {p : Table 3} {a r q z : Label 3}

private theorem drain (v : p r=.decY a q) (w : p q=.decX r z) (l : p z=.halt)
    (x : Nat) : atStep p ⟨q,x,0⟩ (2*x+1) := by
  induction x with
  | zero =>
    refine Route.previous (by simp [stopped,w]) ?_
    simp [atStep,iterateSource,step,w,stopped,l]
  | succ x ih =>
    rw [show 2*(x+1)+1=2*x+1+1+1 by omega]
    refine Route.previous (by simp [stopped,w]) ?_
    simp only [step,w,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    refine Route.previous (by simp [stopped,v]) ?_
    simpa [step,v] using ih

theorem transfer (u : p a=.incX r) (v : p r=.decY a q) (w : p q=.decX r z)
    (l : p z=.halt) (x y : Nat) : atStep p ⟨a,x,y⟩ (2*x+4*y+5) := by
  induction y generalizing x with
  | zero =>
    rw [show 2*x+4*0+5=2*(x+1)+1+1+1 by omega]
    refine Route.previous (by simp [stopped,u]) ?_
    simp only [step,u]
    refine Route.previous (by simp [stopped,v]) ?_
    simpa [step,v] using drain v w l (x+1)
  | succ y ih =>
    rw [show 2*x+4*(y+1)+5=2*(x+1)+4*y+5+1+1 by omega]
    refine Route.previous (by simp [stopped,u]) ?_
    simp only [step,u]
    refine Route.previous (by simp [stopped,v]) ?_
    simpa [step,v] using ih (x+1)

def exampleTable : Table 3 := fun i =>
  if i=0 then .incX 1 else if i=1 then .decY 0 2 else if i=2 then .decX 1 3 else .halt

theorem required {b k : Nat} (v : 0<b) (g : complete (m:=3) 0 b k) : 6*b≤k := by
  have d := transfer (p:=exampleTable) (a:=0) (r:=1) (q:=2) (z:=3)
    rfl rfl rfl rfl (b-1) (b-1)
  have := g exampleTable ⟨0,b-1,b-1⟩ rfl (by simp [covers];omega) _ d
  omega

end Rule30.Two.Column.Path.Four
