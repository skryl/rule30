import Rule30.RecurrentRangeControl
import Rule30.StationCapacity

/-!
The fixed pair and a moving western clock. Holding two neighboring
outputs identical forces an expanding triangle of identical inputs.
This cannot hide the advancing end of the periodic exterior.
-/
namespace Rule30.Recurrent.Station
open Routing.Op StationCapacity

variable {x y : Row} {s i : Int} {k l t H : Nat}

def port (x : Row) (s : Int) := (x s, x s || x (s+1))

def Same (x y : Row) (s : Int) (H : Nat) :=
  ∀ t ≤ H, port (run x t) s = port (run y t) s

theorem Same.past (h : Same x y s H) (a : s-↑H ≤ i) (b : i ≤ s) :
    x i=y i := by
  have g : EqualAt x y s H := fun t p => (Prod.mk.inj (h t p)).1
  have z : ∀ t < H, Input x s t = Input y s t :=
    fun t p => (Prod.mk.inj (h t (by omega))).2
  have e := g.cone z (t:=0) (k:=(s-i).toNat) (by omega)
  rwa [run,run,show s-↑(s-i).toNat=i by omega] at e

theorem border : ground (-272) ≠ ground (-12510) := by decide +kernel

def edge (k : Nat) := -272-6*(k:Int)

theorem compare (h : LeftEq x ground) (g : LeftEq y ground) (p : k<l) :
    ∃ i : Int, edge l-12238 ≤ i ∧ i ≤ edge l ∧
      run x (13*k) i ≠ run y (13*l) i := by
  have f (a : Int) (u : a<0) :
      run x (13*k) (a-6*↑k) = ground a := field h k _ u
  have d (a : Int) (u : a<0) :
      run y (13*l) (a-6*↑l) = ground a := field g l _ u
  have q : run x (13*k) (edge l-12238)=run x (13*k) (edge l) := by
    let j := edge l+6*(k:Int)
    have low : j < -272 := by unfold j edge; omega
    rw [show edge l-12238=j-12238-6*↑k by unfold j; omega,
      f _ (by omega),periodic _ low]
    exact (f _ (by omega)).symm.trans (by rw [show j-6*↑k=edge l by unfold j; omega])
  have v : run y (13*l) (edge l) ≠ run y (13*l) (edge l-12238) := by
    rw [show edge l-12238= -12510-6*↑l by unfold edge; omega,
      d _ (by decide),edge,d _ (by decide)]
    exact border
  by_cases a : run x (13*k) (edge l)=run y (13*l) (edge l)
  · exact ⟨edge l-12238,by omega,by omega,fun b => v (a.symm.trans (q.symm.trans b))⟩
  exact ⟨edge l,by omega,by omega,a⟩

def horizon (s : Int) (l : Nat) := (s - edge l + 12238).toNat

theorem visible (h : LeftEq x ground) (g : LeftEq y ground)
    (p : k<l) (a : edge l≤s) :
    ∃ t ≤ horizon s l, port (run x (13*k+t)) s ≠ port (run y (13*l+t)) s := by
  apply Classical.byContradiction
  intro e
  have b : Same (run x (13*k)) (run y (13*l)) s (horizon s l) := by
    intro t u
    rw [←run_add,←run_add]
    exact Classical.byContradiction (fun f => e ⟨_,u,f⟩)
  obtain ⟨i,m,n,w⟩ := compare h g p
  exact w (b.past (by unfold horizon;omega) (by omega))

end Rule30.Recurrent.Station
