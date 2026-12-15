import Rule30.HiddenTileHollyBridgeCut

/-! The single-site change preserves the whole alarm strip until
the next return. It restores the original control tape there. -/
namespace Rule30.HiddenTile.Holly.Home.Bridge
open Recurrent (frame)
open Fir (view)
open Ivy.Fifo (Word)
open Alder (change)

def editTime (j : Nat) := 156+period*date j+64402
def backTime (j : Nat) := 156+period*(date j+1)
def changed (x : Row) (j : Nat) := change x (editTime j) 2375
def bus (x : Row) (j : Nat) := run x (editTime j)

variable {x y : Row} {d : Bool} {ds : Word} {ks : Code} {t j : Nat} {i : Int}

theorem travel (j : Nat) : backTime j=editTime j+5135 := by
  unfold backTime editTime period
  omega

theorem Split.shadow (h : Split d ks) (g : Held (view x 2370) (load (0::ks) y) (old d))
    (a : t≤5135) (l : i< -65) : run (Mast.flip x 2375) t i=run x t i := by
  by_cases p : t<13
  · apply light_cone
    intro j _ q
    exact if_neg (by omega)
  have m := veto g
  have u := Held.step (a:=[0]) (y:=load ks y) g
  change Held (frame (view x 2370) 1) (load ks y) (act 0 (old d)) at u
  have v : Mast.flip (view x 2370) 5=view (Mast.flip x 2375) 2370 := by
    funext j
    simp only [Mast.flip,view,show 2370+j=2375 ↔ j=5 by omega]
  rw [v] at m
  have e := behind ks m u (t:=t-13) (j:=i-2364)
    (by rw [h.remain];omega) (by rw [h.remain];omega)
  have z (r : Row) : frame (view r 2370) 1=view (run r 13) 2364 := by
    funext j
    rw [frame,Fir.view_run,view,view]
    congr 1 <;> omega
  rwa [z,z,Fir.view_run,Fir.view_run,←run_add,←run_add,Nat.add_sub_of_le (by omega : 13≤t),
    view,view,show 2364+(i-2364)=i by omega] at e

theorem Loaded.crossing (g : Loaded x true true ds) (a : j<ds.length)
    (h : Split (digit ds j) ks) :
    Held (view (bus x j) 2370) (load (0::ks) (supply (feed ds) (date j+1))) (old (digit ds j)) := by
  have v := g.after.stage (date j)
  change Packet _ _ (reg true true ds (date j)) at v
  rw [(high a).1,stored _ _ a] at v
  rw [bus,editTime,run_add,run_add _ 156]
  exact h.atCut v

theorem Loaded.pin (g : Loaded x true true ds) (a : j<ds.length) :
    run x (editTime j) 2375=digit ds j := by
  obtain ⟨_,h⟩ := decomposition (digit ds j)
  have v := bit (g.crossing a h)
  rwa [view,bus,show (2370:Int)+5=2375 by decide] at v

theorem Loaded.shadow (g : Loaded x true true ds) (a : j<ds.length)
    (l : t≤backTime j) (u : i< -65) : changed x j t i=run x t i := by
  by_cases q : t<editTime j
  · rw [changed,change,if_pos q]
  obtain ⟨_,h⟩ := decomposition (digit ds j)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show editTime j≤t by omega)
  rw [travel] at l
  rw [changed,change,if_neg (by omega),Nat.add_sub_cancel_left,run_add]
  exact h.shadow (g.crossing a h) (by omega) u

theorem Loaded.alternate (g : Loaded x true true ds) (a : j<ds.length) :
    let d := digit ds j
    Aligned (changed x j (backTime j)) (feed ds) (date j+1) (reg d (!d) ds (date j+1)) := by
  obtain ⟨_,h⟩ := decomposition (digit ds j)
  dsimp only
  rw [changed,change,travel,if_neg (by omega),Nat.add_sub_cancel_left,
    (cross _ _ a (stored _ _ a)).1]
  exact h.alternate (g.crossing a h)

theorem changed.later (x : Row) (j t : Nat) :
    changed x j (backTime j+t)=run (changed x j (backTime j)) t := by
  rw [changed,change,change,travel,if_neg (by omega),if_neg (by omega),←run_add]
  rw [show editTime j+5135+t-editTime j=editTime j+5135-editTime j+t by omega]

end Rule30.HiddenTile.Holly.Home.Bridge
