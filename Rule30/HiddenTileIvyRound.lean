import Rule30.HiddenTileIvyShield

/-! The ordinary and edited histories of a single turn both
satisfy the same invariant. Only the returned state differs. -/
namespace Rule30.HiddenTile.Ivy
open Willow (Slot encode)
open Twig (Map Strike)
open Fir (view)
open Routing.Op (LeftEq)
open Recurrent (frame)

def departure (r : Nat → Row) := view (r 23509) (-15976)

structure Round (r : Nat → Row) (i : Slot) (m : Map) (y : Row) : Prop where
  early : ∀t,t<15977 → r t probe=run (turn m y) t probe
  shield : Shield r (controls m y)
  later : ∀u,23353≤u → ∀t,r (u+t)=run (r u) t
  fly : Flight (departure r) 16999 i m y

variable {x y : Row} {i a : Slot} {m : Map} {b : Bool} {d j t : Nat}
variable {r s : Nat → Row}

theorem Home.early (g : Home x i m y) (l : t<15977) :
    run x t probe=run (turn m y) t probe :=
  light_cone (fun _ _ _ => g.base _ (by unfold probe at *;omega))

theorem Home.round (g : Home x i m y) : Round (run x) i m y :=
  ⟨fun _ => g.early,g.shield,fun _ _ _ => run_add ..,by exact ⟨by decide,g.start.output⟩⟩

theorem Home.changed (g : Home x (Willow.pair true b) m y) (s : Strike d j) :
    Round (Twig.change x d j) (Willow.pair false b) m y := by
  refine ⟨?_,g.vetoShield s,?_,⟨by decide,g.start.veto s⟩⟩
  · intro t l
    rw [Twig.change,Alder.change,if_pos (by omega),g.early l]
  intro u l t
  exact Pine.afterEdit _ _ _ (by
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega : 15977+d≤u) _ _

theorem Round.pre (g : Round r i m y) (h : Round s a m y) (l : t<23509) :
    r t probe=s t probe := by
  by_cases q : t<15977
  · rw [g.early _ q,h.early _ q]
  by_cases z : t≤23353
  · have e := g.shield.same h.shield (t-15977) (by omega) (-943) (by decide)
    rwa [phase,phase,view,view,show 15977+(t-15977)=t by omega] at e
  rw [show t=23353+(t-23353) by omega,g.later _ (by decide),h.later _ (by decide)]
  apply light_cone
  intro k _ b
  have e := g.shield.same h.shield 7376 (by decide) (15913+k) (by unfold probe at b;omega)
  rwa [phase,phase,view,view,show (-15913:Int)+(15913+k)=k by omega] at e

theorem Flight.before (g : Flight x 16999 i m y) :
    LeftEq (view (run x 143) (-66)) (Twig.warm 0 800 (view (source 16999 m y) 800)) := by
  have q := Willow.route (f:=choose) (y:=lift (source 16999 m y)) g.2
  rw [choose,Willow.unpack.encode] at q
  have c := (Twig.entered (y:=Twig.warm 0 800 (view (source 16999 m y) 800)) q).1
  have z : frame (frame x 10) 1=view (run x 143) (-66) := by
    funext j
    rw [frame,Twig.ten,Fir.view_run,←run_add,view,view]
    congr 1;omega
  rwa [z] at c

theorem Round.warm (g : Round r i m y) (h : Round s a m y) (u : Nat) (l : u<943) :
    r (23509+u) probe=s (23509+u) probe := by
  have f (v : Nat → Row) (b : Slot) (p : Round v b m y) :
      v (23509+u) probe=run (departure v) u (-880) := by
    rw [departure,Fir.view_run,←p.later _ (by decide),view]
    rfl
  rw [f r _ g,f s _ h]
  by_cases w : u<143
  · exact light_cone (fun k _ b => (g.fly.2.base k (by omega)).trans (h.fly.2.base k (by omega)).symm)
  rw [show u=143+(u-143) by omega,run_add,run_add (departure s)]
  apply light_cone
  intro k _ b
  have e := g.fly.before (66+k) (by omega)
  have v := h.fly.before (66+k) (by omega)
  rw [view,show (-66:Int)+(66+k)=k by omega] at e v
  exact e.trans v.symm

end Rule30.HiddenTile.Ivy
