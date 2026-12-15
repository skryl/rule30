import Rule30.ForwardLoomScaleWest

/-! The landing stripe excludes the final approach and all later
ticks. For a sufficiently late pulse the detector is always silent. -/
namespace Rule30.ForwardLoom.Scale
open HiddenTile Weave
open Ruler (frame)

def evolve : Nat → Nat
  | 0 => mark
  | n+1 => tick (evolve n)

theorem overlap : ∀ d : Fin 24, ¬∀ i : Fin 12,
    (evolve d.val).testBit i.val=decide ((d.val+i.val)%2=0) := by
  decide +kernel

variable {x : Row} {t T : Nat}

theorem reached (f : detector.fires (run x t)) (d : Nat) :
    Strip (frame x (t+d)) (-64-↑t) (65-2*d) (evolve d) := by
  induction d with
  | zero => exact (fires x t).mp f
  | succ d ih =>
    rw [←Nat.add_assoc,show 65-2*(d+1)=65-2*d-2 by omega]
    exact ih.next

theorem close (g : Stripe x T) (l : T≤t+23) : ¬detector.fires (run x t) := by
  let d := T-t
  have u : d<24 := by unfold d;omega
  have a : Stripe x (t+d) := by
    rw [show t+d=T+(t-T) by unfold d;omega]
    exact g.later _
  intro f
  apply overlap ⟨d,u⟩
  intro i
  have e := reached f d i.val (by omega)
  dsimp only
  rw [←e,frame,a _ (by omega),decide_eq_decide]
  omega

theorem silent {bs : List Block} {j : Int} {s : Bool}
    (h : Loaded x j bs) (e : x (j+957)=s)
    (r : Lower x (17+offset bs) T) (cut : j-↑(width bs)= -↑T)
    (u : 0<j) (g : T+612≤duration bs s) : ¬detector.eventually x := by
  rintro ⟨t,f⟩
  by_cases near : T≤t+23
  · apply close (r.stripe ?_) near f
    intro d hd
    rw [←cut]
    exact h.idle e (by omega)
  have z : Strip (frame x t) (-↑t-64) 65 mark := by
    rw [show -↑t-64= -64-↑t by omega]
    exact (fires x t).mp f
  exact approach_pin h e (q:=-↑t) (t:=t) (by omega) (by omega) (by omega) (last z)

end Rule30.ForwardLoom.Scale
