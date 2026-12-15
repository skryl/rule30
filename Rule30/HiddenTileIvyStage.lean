import Rule30.HiddenTileIvyLiteral

/-! A turn starting with the ordinary commands already routed.
The literal packet and the earlier stored format feed the
same operations from this point. -/
namespace Rule30.HiddenTile.Ivy.Literal
open Willow (Slot route)
open Twig (Map Strike)
open Fir (view)
open Routing.Op (LeftEq)
open Recurrent (frame)

structure Stage (x : Row) (i : Slot) (m : Map) (y : Row) : Prop where
  base : LeftEq x (turn m y)
  ready : Twig.Start (frame x 10) i (controls m y)

variable {x y : Row} {r : Nat → Row} {m : Map} {i : Slot} {b : Bool} {d j : Nat}

theorem Stage.guard (g : Stage x i m y) : Twig.Ready (Ivy.guard x) i (controls m y) := by
  have e : Twig.guard (frame x 10)=Ivy.guard x := by
    funext k
    rw [Twig.guard,Twig.ten,Fir.view_run,←run_add,Ivy.guard,view,view,view]
    congr 1;omega
  have a := g.ready.ready
  rwa [e] at a

theorem Stage.shield (g : Stage x i m y) : Shield (run x) (controls m y) := by
  have a : phase (run x)=run (Ivy.guard x) := by
    funext k
    rw [phase,Ivy.guard,Fir.view_run,←run_add]
  rw [Shield,a]
  exact ⟨_,i,g.guard.normal,Twig.present _⟩

theorem Stage.filter (g : Stage x (Willow.pair true b) m y) (v : Strike d j) :
    Shield (Twig.change x d j) (controls m y) := by
  have a : phase (Twig.change x d j)=Reed.history (Ivy.guard x) d j := by
    funext k
    rw [phase,Twig.change,Ivy.guard,Fir.view_history,Alder.resume]
  rw [Shield,a]
  exact ⟨_,Willow.pair false b,g.guard.edits _ _,Twig.changed v⟩

theorem Stage.fly (g : Stage x i m y) :
    Flight (departure (run x)) 16999 i m y := by
  have a := route (f:=Twig.outMap id) (y:=loader 16999 m y) g.ready.output
  have e : frame (view (run (frame x 10) 23249) (-15856)) 10=departure (run x) := by
    funext k
    rw [Twig.ten,Twig.ten,Fir.view_run,←run_add,Fir.view_run,←run_add,departure]
    simp only [view]
    congr 1;omega
  rw [e,Twig.outMap,Twig.undo.last] at a
  exact ⟨by decide,a⟩

theorem Stage.veto (g : Stage x (Willow.pair true b) m y) (v : Strike d j) :
    Flight (departure (Twig.change x d j)) 16999 (Willow.pair false b) m y := by
  have l : 15977+d≤23379 := by rcases v with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have a := route (f:=Twig.outMap id) (y:=loader 16999 m y) (g.ready.changed v)
  have h : Twig.edit (frame x 10) d j 23249=view (Twig.change x d j 23379) (-60) := by
    rw [Twig.edit,Twig.ten,Twig.change,show 23379=130+23249 by decide,
      show 15977+d=130+(15847+d) by omega,Alder.resume,Willow.view_change,
      show (-15913:Int)+↑j- -60= -15853+↑j by omega]
  have c : frame (view (view (Twig.change x d j 23379) (-60)) (-15856)) 10=
      departure (Twig.change x d j) := by
    funext k
    rw [Twig.ten,Fir.view_run,Fir.view_run,Twig.change,←Pine.afterEdit _ _ _ l,departure]
    simp only [view]
    congr 1;omega
  rw [h,c,Twig.outMap,Twig.undo.last] at a
  exact ⟨by decide,a⟩

end Rule30.HiddenTile.Ivy.Literal
