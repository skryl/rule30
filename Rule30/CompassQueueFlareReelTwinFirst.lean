import Rule30.CompassQueueFlareReelTwinRead

/-! For each early command the fixed decoder yields the real source configuration. All heads also occur as literal cells. Both generated high symbols appear at site 21. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Twin

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

open Packet (Has evolve)
variable {f : Nat → Row} {d k m i j t r s : Nat} {x : Row}
open Latch (Pool Round)
variable {a b : Bool}

set_option maxHeartbeats 3000000 in
private theorem check : ∀a b : Bool,∀j : Fin 8,
    let t := contact j.val
    let y := source [a,b] j.val
    sameState (read (sample a b) t)=sameState y ∧
    y.tape.head?=some (sample a b t (headSite j.val)) := by decide +kernel

private theorem bounds : ∀j : Fin 8,
    2≤contact j.val ∧ contact j.val≤15 ∧ 0≤headSite j.val ∧ headSite j.val≤21 := by
  decide +kernel

theorem first (a b : Bool) (h : j<8) :
    inspect (lane a b) j=source [a,b] j ∧
    (source [a,b] j).tape.head?=some (lane a b (contact j) (headSite j)) := by
  have w := check a b ⟨j,h⟩
  have g := bounds ⟨j,h⟩
  dsimp only at w g
  rw [inspect,stamp,if_pos h,exact_sample _ _ (by omega) (by omega) (by omega)]
  refine ⟨Eq.trans ?_ (injective w.1),w.2⟩
  apply columns
  intro i l
  exact ⟨exact_sample _ _ (by omega) (by omega) (by omega),
    exact_sample _ _ (by omega) (by omega) (by omega),
    exact_sample _ _ (by omega) (by omega) (by omega)⟩

theorem written_pair (a b : Bool) :
    inspect (lane a b) 4=low [false,a,false,b] ∧
    lane a b 12 21=a ∧ lane a b 15 21=b := by
  have s := (first a b (j:=5) (by decide)).2
  have t := (first a b (j:=7) (by decide)).2
  rw [(first _ _ (by decide)).1]
  cases a <;> cases b <;> exact ⟨rfl,(Option.some.inj s).symm,(Option.some.inj t).symm⟩

private theorem table8 : ∀ a b : Bool,
    sameState (read (sample a b) 17)=sameState (low (live ([a,b].count true))) ∧
    (sample a b 17 7=decide (a≠b) ∨ a=false ∧ b=false) := by decide +kernel

theorem eight (a b : Bool) :
    read (lane a b) 17=low (live ([a,b].count true)) := by
  refine Eq.trans ?_ (injective (table8 a b).1)
  apply columns
  intro i l
  exact ⟨exact_sample _ _ (by decide) (by omega) (by omega),
    exact_sample _ _ (by decide) (by omega) (by omega),
    exact_sample _ _ (by decide) (by omega) (by omega)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Twin
