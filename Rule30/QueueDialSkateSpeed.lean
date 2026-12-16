import Rule30.QueueDialGaugeResult

/-! Six stalls in twelve ordinary updates force a change at one of the first six positions inside the light cone of every sufficiently deep dyadic return. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Skate
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open Gauge (rail)
open Cursor (seek)
local notation "meter" => Bearing.clock
local notation "unitClock" => Portico.unit
theorem corridor {x : Row} (h : Flare.Base x 0 78) :
    Flare.Base (run x 12) (-6) 540 := by
  have h₀ := h
  have h1 : Flare.Base (run x 1) (0) 117 :=
    h₀.next (d:=false) (.inr (.inl (by decide)))
  have h2 : Flare.Base (run x 2) (0) 156 :=
    h1.next (d:=false) (.inr (.inl (by decide)))
  have h3 : Flare.Base (run x 3) (-1) 194 :=
    h2.next (d:=true) (.inl rfl)
  have h4 : Flare.Base (run x 4) (-1) 233 :=
    h3.next (d:=false) (.inr (.inl (by decide)))
  have h5 : Flare.Base (run x 5) (-1) 272 :=
    h4.next (d:=false) (.inr (.inl (by decide)))
  have h6 : Flare.Base (run x 6) (-2) 310 :=
    h5.next (d:=true) (.inl rfl)
  have h7 : Flare.Base (run x 7) (-3) 348 :=
    h6.next (d:=true) (.inl rfl)
  have h8 : Flare.Base (run x 8) (-3) 387 :=
    h7.next (d:=false) (.inr (.inl (by decide)))
  have h9 : Flare.Base (run x 9) (-4) 425 :=
    h8.next (d:=true) (.inl rfl)
  have h10 : Flare.Base (run x 10) (-5) 463 :=
    h9.next (d:=true) (.inl rfl)
  have h11 : Flare.Base (run x 11) (-6) 501 :=
    h10.next (d:=true) (.inl rfl)
  have h12 : Flare.Base (run x 12) (-6) 540 :=
    h11.next (d:=false) (.inr (.inl (by decide)))
  exact h12

theorem below {x : Row} (h : Flare.Base x 0 78) (t : Nat) (e : 12≤t) (i : Int)
    (l : i+2*↑t<6) : frame x t i=Flare.bit (78+i+40*↑t) := by
  have g : run x t=run (run x 12) (t-12) := by rw [←run_add,Nat.add_sub_of_le e]
  rw [frame,g,(corridor h).below _ _ (by omega)]
  congr 1;omega

def off (u : Int) (k : Nat) := Flare.bit (78-2*u+↑k) != Flare.bit (78+38*u+↑k)

set_option maxHeartbeats 2000000 in
private theorem finite : ∀r : Fin 143,r.val≠0 → (List.range 6).any (off r.val)=true := by
  decide +kernel

theorem sample (j : Nat) :
    let t : Nat := 2^j
    ∃k : Nat,k<6 ∧ off (↑t) k=true := by
  let t : Nat := 2^j
  let r : Fin 143 := ⟨t%143,Nat.mod_lt _ (by decide)⟩
  have g : t%143=r.val := rfl
  have z : r.val≠0 := by
    have h : (40*(t:Int))%143≠0 := Flare.odd j
    omega
  obtain ⟨k,e,f⟩ := List.any_eq_true.mp (finite r z)
  have y : off (↑t) k=off r.val k := by
    rw [off,off,Flare.same (j:=78-2*↑r.val+↑k) (by omega),
       Flare.same (i:=78+38*↑t+↑k) (j:=78+38*↑r.val+↑k) (by omega)]
  exact ⟨k,List.mem_range.mp e,y.trans f⟩

theorem target {x : Row} (h : Flare.Base x 0 78) (j : Nat) (l : 12≤2^j) :
    ∃i : Int,-2*↑(2^j:Nat)≤i ∧ frame x (2^j) i≠x i := by
  let t : Nat := 2^j
  obtain ⟨k,e,f⟩ := sample j
  change off (↑t) k=true at f
  change 12≤t at l
  let i := -2*↑t+(k:Int)
  refine ⟨i,by unfold i t;omega,?_⟩
  change frame x t i≠x i
  rw [below h t l i (by unfold i;omega),h i (by unfold i;omega),Int.sub_zero,
    show 78+i+40*↑t=78+38*↑t+↑k by unfold i;omega,
    show 78+i=78-2*↑t+↑k by unfold i;omega]
  exact Ne.symm (bne_iff_ne.mp f)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Skate
