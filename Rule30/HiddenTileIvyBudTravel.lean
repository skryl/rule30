import Rule30.HiddenTileIvyBudStage

/-! Extend the eastward leg by 18 sites per group of three
commands. The reset packet overshoots the original station.
Reading the hidden bit brings the packet back to its address. -/
namespace Rule30.HiddenTile.Ivy.Bud
open Two.Feedback.Five (Held)
open Recurrent (frame)
open Twig (Strike)
open Willow (Slot encode)
open Fir (view)

def position (n u : Nat) : Int := 18*(↑n+2)-18*↑u
def moment (n u : Nat) := stamp n+39*u
def checkpoint (r : Nat → Row) (n u : Nat) := view (r (moment n u)) (position n u)
def next (i : Slot) := recovered (product i)

structure Travel (r : Nat → Row) (i : Slot) (n : Nat) (y : Row) : Prop where
  early : ∀t,t<15977 → r t probe=run (program n y) t probe
  shield : Shield r (input n y)
  later : ∀u,23353≤u → ∀t,r (u+t)=run (r u) t
  fly : Flight (departure r) (reach n) i clear (stages (n+1) y)

variable {x y : Row} {i : Slot} {r : Nat → Row} {b : Bool} {d j n t u : Nat}

theorem Stage.early (g : Stage x i n y) (l : t<15977) :
    run x t probe=run (program n y) t probe :=
  light_cone (fun _ _ _ => g.base _ (by unfold probe at *;omega))

theorem Stage.travel (g : Stage x i n y) : Travel (run x) i n y :=
  ⟨fun _ => g.early,g.shield,fun _ _ _ => run_add ..,g.fly⟩

theorem Stage.changed (g : Stage x (Willow.pair true b) n y) (v : Strike d j) :
    Travel (Twig.change x d j) (Willow.pair false b) n y := by
  refine ⟨?_,g.filter v,?_,g.veto v⟩
  · intro u l
    rw [Twig.change,Alder.change,if_pos (by omega),g.early l]
  intro u l t
  exact Pine.afterEdit _ _ _ (by
    rcases v with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega : 15977+d≤u) _ _

private theorem coords {v w : Int} (h : t=u) (e : v=w) : r t v=r u w := by rw [h,e]

theorem Travel.start (g : Travel r i n y) :
    Residue (checkpoint r n 0) (stages (n+1) y) (product i) := by
  have e : view (run (departure r) (1446+10*reach n)) (↑(reach n)-1023)=checkpoint r n 0 := by
    funext k
    rw [departure,Fir.view_run,←g.later _ (by decide),checkpoint,view,view,view]
    unfold moment position stamp reach
    apply coords <;> omega
  have a := flight g.fly
  rwa [e] at a

theorem Travel.atStep (g : Travel r i n y) (u : Nat) :
    frame (checkpoint r n 0) (3*u)=checkpoint r n u := by
  funext k
  rw [checkpoint,frame,Fir.view_run,←g.later _ (by unfold moment stamp;omega),checkpoint,view,view]
  unfold moment position
  apply coords <;> omega

theorem Travel.stored (g : Travel r i n y) (l : u≤n) :
    Dormant (checkpoint r n (u+1)) (stages (n-u) y) (product i) := by
  rw [←g.atStep]
  exact g.start.stored l

theorem Travel.output (g : Travel r i n y) : Held (r (length n)) y (encode (next i)) := by
  have e : checkpoint r n (n+2)=r (length n) := by
    funext k
    rw [checkpoint,view,show position n (n+2)=0 by unfold position;omega,Int.zero_add,
      show moment n (n+2)=length n by unfold moment length stamp;omega]
  have z := g.start.finish
  rw [tally,g.atStep,e] at z
  exact z

end Rule30.HiddenTile.Ivy.Bud
