import Rule30.HiddenTileIvyRound

/-! The station lies below the entire outgoing path after
its brief excursion. The continuation of the signal program
determines the remaining samples independently of the packet. -/
namespace Rule30.HiddenTile.Ivy
open Willow (Slot)
open Twig (Map)
open Ruler (frame)
open Fir (view)

variable {x v y : Row} {i a : Slot} {m : Map} {t : Nat} {r s : Nat → Row}

theorem Launched.lower (g : Launched x 16999 i y) (h : Launched v 16999 a y)
    (l : t≤date 16999) : ∀j,j<rail 16999-2 → frame x t j=frame v t j := by
  induction t with
  | zero =>
    intro j e
    rw [Ruler.origin,Ruler.origin,g.2.1 _ (by unfold rail at e;omega),h.2.1 _ (by unfold rail at e;omega)]
  | succ t ih =>
    intro j e
    have eq (k : Int) (u : k<rail 16999) : frame x t k=frame v t k := by
      by_cases b : k<rail 16999-2
      · exact ih (by omega) k b
      rw [g.free.fence (by omega) (by omega) u,h.free.fence (by omega) (by omega) u]
    rw [Ruler.add,Ruler.add v,Rotor.tick,Rotor.tick,
      eq _ (by omega),eq _ (by omega),eq _ (by omega)]

theorem Launched.late (g : Launched x 16999 i y) (h : Launched v 16999 a y)
    (l : horizon<t) (u : t≤170493) : run x t (-14)=run v t (-14) := by
  by_cases b : t≤153169
  · have fixed (z : Row) (q : Slot) (p : Corridor z 16999 q) :
        run z t (-14)=Rotor.Front.Pair.Compass.bit (17+10*↑t) := by
      obtain ⟨_,w,f,e⟩ := p
      have a := Ruler.same e t (-14-↑t) (by unfold rail;omega)
      rw [frame,frame,Int.sub_add_cancel] at a
      rw [a,f.passed (by unfold horizon at l;omega),ordinary _ _ (by unfold horizon at l;omega)]
    rw [fixed _ _ g.free,fixed _ _ h.free]
  by_cases d : t≤date 16999
  · have e := g.lower h d (-14-↑t) (by unfold rail;omega)
    rwa [frame,frame,Int.sub_add_cancel] at e
  rw [show t=date 16999+(t-date 16999) by omega,run_add,run_add v]
  apply light_cone
  intro j _ z
  have e := g.lower h (Nat.le_refl _) (j-↑(date 16999)) (by unfold rail date at *;omega)
  rwa [frame,frame,Int.sub_add_cancel] at e

theorem Round.exit (g : Round r i m y) (u : Nat) :
    r (gate+u) probe=run (releaseAt (departure r)) u (-14) := by
  rw [releaseAt,Fir.view_run,←run_add,departure,Fir.view_run,←g.later _ (by decide),view,view]
  rw [←Nat.add_assoc]
  rfl

theorem Round.equal (g : Round r i m y) (h : Round s a m y) (l : t<period) :
    r t probe=(if gate≤t ∧ t≤gate+horizon then wave i (t-gate) else s t probe) := by
  by_cases e : t<gate
  · rw [if_neg (by omega)]
    by_cases z : t<23509
    · exact g.pre h z
    rw [show t=23509+(t-23509) by omega]
    exact g.warm h _ (by unfold gate at e;omega)
  by_cases u : t≤gate+horizon
  · rw [if_pos (by omega)]
    have z := Flight.sensed (r:=r) g.fly (g.later 23509 (by decide)) (t-gate) (by omega)
    rwa [show gate+(t-gate)=t by omega] at z
  rw [if_neg (by omega),show t=gate+(t-gate) by omega,g.exit,h.exit]
  exact g.fly.launch.late h.fly.launch (by omega) (by unfold period gate at *;omega)

end Rule30.HiddenTile.Ivy
