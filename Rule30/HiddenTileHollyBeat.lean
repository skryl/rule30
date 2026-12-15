import Rule30.HiddenTileHollyPeriod
import Rule30.HiddenTileAshLane

/-! Site −850 sees exactly one missing high for input 100.
The other seven inputs never reach this far west. -/
namespace Rule30.HiddenTile.Holly.Home

open Ruler (frame)
open Rotor.Front.Pair.Compass (stock)

def beat (i : Value) (t : Nat) : Bool :=
  if i=0 ∧ t=326 then false else stock (99+t) (-60-↑t)

set_option maxHeartbeats 80000000
set_option maxRecDepth 8000

private theorem scan : ∀i : Value,∀t : Fin 351,
    (Rule30.Packet.evolve (packed i) t.val).testBit (672-t.val)=beat i t.val := by
  decide +kernel

private theorem contactValue : ∀i : Value,
    let z := Rule30.Packet.evolve (packed i) 325
    z.testBit 346=true ∧ z.testBit 347=false ∧ z.testBit 348=decide (i=0) := by
  decide +kernel

private theorem clearance : ∀i : Value, -60-↑(tick i)≤gap i-3+1 := by decide +kernel

variable {x y v : Row} {i a : Value} {t n : Nat}

theorem Trigger.beat (h : Trigger x i) (t : Nat) : run x t (-60)=Home.beat i t := by
  by_cases q : t<351
  · have g := h.raw.after (m:=673-t) t (by omega) (672-t) (by omega)
    rw [show (-60:Int)= -732+↑t+↑(672-t:Nat) by omega,←g]
    exact scan i ⟨t,q⟩
  have u := times i
  have w := clearance i
  have g := Ash.corridor h.begins (r:=t-tick i) (i:= -60-↑t) (by omega)
  rw [←Ruler.add,show tick i+(t-tick i)=t by omega,
    show 99+tick i+(t-tick i)=99+t by omega,frame,Int.sub_add_cancel] at g
  rwa [Home.beat,if_neg (by omega)]

theorem Corridor.gate (g : Corridor x n i) :
    run x 325 (-61)=true ∧ run x 325 (-60)=false ∧ run x 325 (-59)=decide (i=0) := by
  obtain ⟨_,w,h,s⟩ := g
  have eq (k : Nat) (a : 346≤k) (b : k≤348) :
      run x 325 (-732+↑(325:Nat)+↑k)=(Rule30.Packet.evolve (packed i) 325).testBit k := by
    have r := Ruler.same s 325 (-732+↑k) (by unfold rail;omega)
    rw [frame,frame,show (-732:Int)+↑k+↑(325:Nat)= -732+↑(325:Nat)+↑k by omega] at r
    exact r.trans ((h.raw.after (m:=349) 325 (by decide) k (by omega)).symm)
  exact ⟨(eq 346 (by decide) (by decide)).trans (contactValue i).1,
    (eq 347 (by decide) (by decide)).trans (contactValue i).2.1,
    (eq 348 (by decide) (by decide)).trans (contactValue i).2.2⟩

theorem Corridor.hears (g : Corridor x n i) (a : rail n-2≤ -60-↑t) :
    run x t (-60)=beat i t := by
  obtain ⟨_,w,h,e⟩ := g
  have s := Ruler.same e t (-60-↑t) a
  rw [frame,frame,Int.sub_add_cancel] at s
  exact s.trans (h.beat t)

theorem Launched.lower (g : Launched x n i y) (h : Launched v n a y)
    (l : t≤date n) : ∀j,j<rail n-2 → frame x t j=frame v t j := by
  induction t with
  | zero =>
    intro j e
    rw [Ruler.origin,Ruler.origin,g.2.1 _ (by unfold rail at e;omega),h.2.1 _ (by unfold rail at e;omega)]
  | succ t ih =>
    intro j e
    have eq (k : Int) (u : k<rail n) : frame x t k=frame v t k := by
      by_cases b : k<rail n-2
      · exact ih (by omega) k b
      rw [g.free.fence (by omega) (by omega) u,h.free.fence (by omega) (by omega) u]
    rw [Ruler.add,Ruler.add v,Rotor.tick,Rotor.tick,
      eq _ (by omega),eq _ (by omega),eq _ (by omega)]

theorem Launched.same (g : Launched x 5752 i y) (h : Launched v 5752 a y)
    (l : t≤58276) (d : t≠326) : run x t (-60)=run v t (-60) := by
  by_cases b : rail 5752-2≤ -60-↑t
  · rw [g.free.hears b,h.free.hears b,beat,beat,if_neg (by omega),if_neg (by omega)]
  by_cases p : t≤date 5752
  · have e := g.lower h p (-60-↑t) (by omega)
    rwa [frame,frame,Int.sub_add_cancel] at e
  rw [show t=date 5752+(t-date 5752) by omega,run_add,run_add v]
  apply light_cone
  intro j _ z
  have e := g.lower h (Nat.le_refl _) (j-↑(date 5752)) (by unfold rail date at *;omega)
  rwa [frame,frame,Int.sub_add_cancel] at e

end Rule30.HiddenTile.Holly.Home
