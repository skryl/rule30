import Rule30.TwoRayCounterfactual

/-!
A concrete causal separation with just two labels. Repeatedly test X
until positive. At X=0 a single edited result at any occurrence causes
a permanent halt. At X=1 the first edit changes halt into an infinite
zero loop. The second register is arbitrary throughout.
-/
namespace Rule30.Two.Ray.Field.Latch
open Ruler
open Stored (input)

def table : Table 1 := fun q => if q.val=0 then .decX 1 0 else .halt
def active (x y : Nat) : State 1 := ⟨0,x,y⟩
def final (y : Nat) : State 1 := ⟨1,0,y⟩
def initial (x y : Nat) := board (input table (active x y))

theorem idle (n y : Nat) : iterateSource (step table) (active 0 y) n=active 0 y := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem done (n y : Nat) : iterateSource (step table) (final y) n=final y :=
  Two.fixed (by rfl) _

theorem result (n y : Nat) :
    let s := iterateSource Board.advance (initial 0 y) n
    s.read 6=false ∧ answer s.row=true ∧
    (∀ j, s.edited.row j≠frame s.row 14 j ↔ j=5) ∧
    ∀ k, (iterateSource Board.advance s.edited.respond k).read 6=true := by
  intro s
  have a : Ready s table (active 0 y) := by
    rw [← idle n y]
    exact trajectory _ _ _
  have b : s.read 6=false := a.read 6 (by unfold size;omega)
  refine ⟨b,a.signal,s.one,fun k => ?_⟩
  have e := a.edited.trajectory k
  change Ready _ table (iterateSource (step table) (final y) k) at e
  rw [done] at e
  exact e.halt.mpr rfl

theorem suppressed (y k : Nat) :
    let s := initial 1 y
    answer s.row=false ∧ s.advance.read 6=true ∧
    (∀ j, s.edited.row j≠frame s.row 14 j ↔ j=5) ∧
    (iterateSource Board.advance s.edited.respond k).read 6=false := by
  intro s
  have a : Ready s table (active 1 y) := start _ _
  have b : Ready s.advance table (final y) := a.advance
  refine ⟨a.signal,b.halt.mpr rfl,s.one,?_⟩
  have e := a.edited.trajectory k
  change Ready _ table (iterateSource (step table) (active 0 y) k) at e
  rw [idle] at e
  exact e.read 6 (by unfold size;omega)

end Rule30.Two.Ray.Field.Latch
