import Rule30.HiddenTileIvyGapResult

/-! On each of the three samples carrying packet data at site
zero, the site immediately to the west is high. The OR in
Rule 30 therefore masks the data on the next tick. -/
namespace Rule30.HiddenTile.Ivy
open Willow (Slot)
open Twig (Feed Map)
open Fir (view)

def sensitive (u : Nat) := u=24483 ∨ u=24517 ∨ u=24616

variable {x y : Row} {i : Slot} {m : Map} {t u k n : Nat} {f : Feed}

set_option maxHeartbeats 2000000 in
theorem maskTable (i : Slot) :
    (Packet.evolve (packed i) 31).testBit 354=true ∧
    (Packet.evolve (packed i) 65).testBit 320=true ∧
    (Packet.evolve (packed i) 164).testBit 221=true := by
  decide +revert +kernel

theorem Trigger.mask (g : Trigger x i) (a : sensitive (gate+u)) : run x u (-15)=true := by
  unfold sensitive gate at a
  have q := g.raw.after (m:=386-u) u (by omega) (385-u) (by omega)
  rw [show (-400:Int)+↑u+↑(385-u:Nat)= -15 by omega] at q
  rw [←q]
  rcases (show u=31 ∨ u=65 ∨ u=164 by omega) with rfl|rfl|rfl
  · exact (maskTable i).1
  · exact (maskTable i).2.1
  exact (maskTable i).2.2

theorem Corridor.mask (g : Corridor x 16999 i) (a : sensitive (gate+u)) :
    run x u (-15)=true := by
  obtain ⟨_,y,h,e⟩ := g
  have z := Ruler.same e u (-15-↑u) (by unfold rail;unfold gate sensitive at a;omega)
  rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel] at z
  exact z.trans (h.mask a)

theorem Home.mask (g : Home x i m y) (a : sensitive t) : run x t (probe-1)=true := by
  have h := a
  unfold sensitive at h
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show gate≤t by unfold gate;omega)
  have z : Flight (view (run x 23509) (-15976)) 16999 i m y := ⟨by decide,g.start.output⟩
  have b := z.launch.free.mask a
  rw [releaseAt,Fir.view_run,←run_add,Fir.view_run,←run_add,view,view] at b
  rw [gate,probe,show 24452+u=23509+(943+u) by omega]
  exact b

theorem Aligned.mask (g : Aligned x f n i) (a : sensitive (t%period)) :
    run x t (probe-1)=true := by
  have z := (g.after (t/period)).ready.mask a
  rwa [orbit,←run_add,Nat.div_add_mod] at z

end Rule30.HiddenTile.Ivy
