import Rule30.HiddenTileIvyBudAfter

/-! Every sample through the reset agrees between turns
except for the three Ivy sensor positions. -/
namespace Rule30.HiddenTile.Ivy.Bud
open Willow (Slot encode)
open Fir (view)
open Routing.Op (LeftEq)
open Recurrent (frame)

variable {x y : Row} {r s : Nat → Row} {i a : Slot} {n t : Nat}

theorem Travel.pre (g : Travel r i n y) (h : Travel s a n y) (l : t<23509) :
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

theorem before (g : Flight x (reach n) i clear (stages (n+1) y)) :
    LeftEq (view (run x 143) (-66)) (Twig.warm 0 800 (view (source (reach n) clear (stages (n+1) y)) 800)) := by
  have q := Willow.route (f:=choose) (y:=lift (source (reach n) clear (stages (n+1) y))) g.2
  rw [choose,Willow.unpack.encode] at q
  have c := (Twig.entered (y:=Twig.warm 0 800 (view (source (reach n) clear (stages (n+1) y)) 800)) q).1
  have z : frame (frame x 10) 1=view (run x 143) (-66) := by
    funext j
    rw [frame,Twig.ten,Fir.view_run,←run_add,view,view]
    congr 1;omega
  rwa [z] at c

theorem Travel.warm (g : Travel r i n y) (h : Travel s a n y) (u : Nat) (l : u<943) :
    r (23509+u) probe=s (23509+u) probe := by
  have f (v : Nat → Row) (b : Slot) (p : Travel v b n y) :
      v (23509+u) probe=run (departure v) u (-880) := by
    rw [departure,Fir.view_run,←p.later _ (by decide),view]
    rfl
  rw [f r _ g,f s _ h]
  by_cases w : u<143
  · exact light_cone (fun k _ b => (g.fly.2.base k (by omega)).trans (h.fly.2.base k (by omega)).symm)
  rw [show u=143+(u-143) by omega,run_add,run_add (departure s)]
  apply light_cone
  intro k _ b
  have e := before g.fly (66+k) (by omega)
  have v := before h.fly (66+k) (by omega)
  rw [view,show (-66:Int)+(66+k)=k by omega] at e v
  exact e.trans v.symm

theorem Travel.exit (g : Travel r i n y) (u : Nat) :
    r (gate+u) probe=run (releaseAt (departure r)) u (-14) := by
  rw [releaseAt,Fir.view_run,←run_add,departure,Fir.view_run,←g.later _ (by decide),view,view]
  rw [←Nat.add_assoc]
  rfl

theorem Travel.toReset (g : Travel r i n y) (h : Travel s a n y) (l : t<stamp n) :
    r t probe≠s t probe ↔ differs i a t := by
  by_cases e : t<gate
  · have v : r t probe=s t probe := by
      by_cases z : t<23509
      · exact g.pre h z
      rw [show t=23509+(t-23509) by omega]
      exact g.warm h _ (by unfold gate at e;omega)
    exact iff_of_false (fun q => q v) (by unfold differs gate at *;omega)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
  rw [g.exit,h.exit]
  by_cases z : u≤horizon
  · rw [response g.fly.launch.free z,response h.fly.launch.free z,wave.diff]
  have b := late g.fly.launch h.fly.launch (Nat.lt_of_not_ge z)
    (by unfold gate stamp at l;unfold reach;omega)
  exact iff_of_false (fun q => q b) (by unfold differs gate horizon at *;omega)

end Rule30.HiddenTile.Ivy.Bud
