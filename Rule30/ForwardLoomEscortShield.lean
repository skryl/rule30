import Rule30.ForwardLoomScaleLayout
import Rule30.CompassQueueFlareClosed
import Rule30.CompassQueueFlareClock
import Rule30.CompassQueueFlareBack
import Rule30.HiddenTileSirenSync

/-! A protected Flare field replaces the alternating western stripe.
Its dyadic witnesses support a raw Queue throughout the comparison. -/
namespace Rule30.ForwardLoom.Escort
open Rotor.Front.Pair.Compass.Queue.Flare
open HiddenTile
open Scale (detector mark evolve)

def target (i : Int) :=
  if i< -9 then bit (18+(i+9)) else (4:Nat).testBit (i+9).toNat

def Closed (x : Row) := ∀ i : Int, i<0 → x i=target i

private def moved (x : Row) : Row := fun i => x (i-15)

private theorem moved_run (x : Row) (t : Nat) (i : Int) :
    run (moved x) t i=run x t (i-15) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih]
    congr 2 <;> omega

theorem Closed.begin {x : Row} (h : Closed x) : Rounds.Protected (moved x) 0 0 := by
  constructor
  · intro i hi
    rw [moved,h _ (by unfold gate at hi;omega),target,if_pos (by unfold gate at hi;omega)]
    congr 1
    unfold gate
    omega
  have e : Center.Reverse.word (moved x) (gate 0) 9=4 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases g : i<9
    · rw [Center.word_bit _ _ g,moved,h _ (by unfold gate;omega),target,if_neg (by unfold gate;omega),
        show (gate 0+↑i-15+9).toNat=i by unfold gate;omega]
    have f := Center.Reverse.short (moved x) (gate 0) 9
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le f
      (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 4<2^9 by decide)
        (Nat.pow_le_pow_right (by decide) (by omega)))]
  rw [e]
  decide +kernel

theorem Closed.hold {x : Row} (h : Closed x) (t : Nat) :
    Base (run x t) (-9) (18+39*↑(t%11)) := by
  have v := (Rounds.persist h.begin t).1
  rw [Nat.zero_add] at v
  intro i hi
  have w := v (i+15) (by unfold gate;omega)
  rw [moved_run,show i+15-15=i by omega,show i+15-gate 0=i-(-9) by unfold gate;omega] at w
  exact w

private theorem prior : ∀ d : Fin 24, ¬∀ i : Fin 18,
    (evolve d.val).testBit i.val=bit (18+(-64+↑d.val+↑i.val+9)) := by
  decide +kernel

private theorem after : ∀ d : Fin 11, ¬∀ i : Fin 24,
    mark.testBit i.val=bit (18+39*↑d.val+(-64+↑i.val+9)) := by
  decide +kernel

theorem Closed.quiet {x : Row} {T t : Nat} (h : Closed (run x T)) (u : T≤t+23) :
    ¬detector.fires (run x t) := by
  intro f
  by_cases l : t≤T
  · let d := T-t
    apply prior ⟨d,by unfold d;omega⟩
    intro i
    have a := Scale.reached f d i.val (by unfold d;omega)
    rw [Ruler.frame,show (-64:Int)-↑t+↑i.val+↑(t+d)= -64+↑d+↑i.val by omega,
      show t+d=T by unfold d;omega,h _ (by unfold d;omega),target,if_pos (by unfold d;omega)] at a
    exact a.symm
  let d := t-T
  apply after ⟨d%11,by omega⟩
  intro i
  have a := (Scale.fires x t).mp f i.val (by omega)
  have b := h.hold d (-64+↑i.val) (by omega)
  rw [←run_add,show T+d=t by unfold d;omega,show (-64:Int)+↑i.val-(-9)= -64+↑i.val+9 by omega] at b
  rw [Ruler.frame,show (-64:Int)-↑t+↑i.val+↑t= -64+↑i.val by omega,b] at a
  exact a.symm

end Rule30.ForwardLoom.Escort
