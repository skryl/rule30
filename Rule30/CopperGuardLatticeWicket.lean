import Rule30.CopperGuardLatticeSpread
import Rule30.CouplerStripeRay
/-! Every positive spatial period fails at arbitrarily many
separated positions simultaneously on any permanently waiting
orbit. The gate's eleven-symbol trace has no western phase. -/
namespace Rule30.Copper.GuardLattice
open Coupler.Wicket
open Coupler.Wicket.Dual (Digit cell combine target trace pass)
open Rotor.Front.Pair.Compass.Queue.Flare
set_option maxRecDepth 8192
set_option maxHeartbeats 560000
set_option Elab.async false

open Coupler.Stripe (offset offsetRun)

variable {x : Row} {a : Int} {p : Nat}

private theorem different : ∀i : Fin 143,¬∀j : Fin 11,
    bit (2-↑i.val+39*↑j.val)=cell (target j.val) := by
  decide +kernel

theorem phase (p : Nat) : ∃j<11,bit (2-↑p+39*↑j)≠cell (target j) := by
  apply Classical.byContradiction
  intro e
  apply different ⟨p%143,by omega⟩
  intro j
  dsimp only
  apply Classical.byContradiction
  intro h
  apply e
  refine ⟨j,j.isLt,?_⟩
  rw [same (j:=2-↑(p%143:Nat)+39*↑j.val) (by omega)]
  exact h

theorem locked (h : ∀t,Base (run x t) a (2+39*↑t)) (r : trace x a=target)
    (u : 0<p) : Recurs x (offset x (-↑p)) a 10 := by
  obtain ⟨j,l,e⟩ := phase p
  intro s
  let k := (s+10-j)/11
  let t := 11*k+j
  refine ⟨t,by unfold t k;omega,by unfold t k;omega,?_⟩
  have d : run x t a=cell (target j) := by
    have v : ∀v w,v=cell (Dual.letter v w) := by decide
    rw [v (run x t a) (run x t (a+1)),←trace,r,Dual.hop]
  rw [Mark,Int.natCast_zero,Int.add_zero,d,offsetRun,Coupler.Stripe.offset,h t _ (by omega),
    same (j:=2-↑p+39*↑j) (by unfold t;omega)]
  exact Ne.symm e

theorem permanent (r : Ready x a) (l : ∀j,¬Low x a j) (u : 0<p) :
    Recurs x (offset x (-↑p)) a 10 := by
  apply locked _ (Dual.complete r l) u
  intro t i b
  rw [quiet r l t b]
  exact same (by omega)

def Mismatches (x : Row) (a : Int) (p m : Nat) :=
  ∃t,∃f : Nat → Nat,∀i≤m,
    run x t (a+↑(f i+p))≠run x t (a+↑(f i)) ∧ ∀j<i,f j+p<f i

theorem disorder (h : Recurs x (offset x (-↑p)) a 10) (m : Nat) :
    Mismatches x a p m := by
  obtain ⟨t,f,v⟩ := h.sparse m p
  refine ⟨t,fun i => f i-p,?_⟩
  intro i l
  dsimp only
  obtain ⟨u,y,z⟩ := v i l
  rw [Mark,offsetRun,Coupler.Stripe.offset,show a+↑(f i)+ -↑p=a+↑(f i-p:Nat) by omega] at y
  rw [Nat.sub_add_cancel u]
  refine ⟨y,?_⟩
  intro j b
  have := z _ b
  have := (v j (by omega)).1
  omega

theorem waiting (r : Ready x a) (l : ∀j,¬Low x a j) (u : 0<p) (m : Nat) :
    Mismatches x a p m := disorder (permanent r l u) m

theorem Installation.many {α : Type} {g : Graph α} {v w : Nat → α}
    (h : Installation g v w) (u : 0<p) (m : Nat) (a : Int) :
    Mismatches (seed g v a) a p m := by
  apply disorder (locked _ (h.traceEq a) u)
  intro t
  obtain ⟨_,_,_,y⟩ := h.grid a t
  exact y.1

end Rule30.Copper.GuardLattice
