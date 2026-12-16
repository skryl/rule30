import Rule30.CompassQueueFlareReelTwin

/-! Two high inputs leave the entire orbit pure. Either high alone closes the one-pair boundary. No high gives the first horizontal and vertical alarms at ticks 16 and 17. -/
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

theorem base (a b : Bool) : Base (row a b) 6 44 := by
  intro y l
  rw [row,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),bare]
  exact same (by omega)

private theorem one_left : ∀a b : Bool,a≠b →
    (Latch.hold 0).testBit (((evolve (image a b) 17) >>> 19)%2^14)=true ∧
    ∀i : Fin 19,(evolve (image a b) 17).testBit i.val=
      bit (44+39*6+(↑i.val-19)) := by decide +kernel

theorem gate (e : a≠b) : Latch.Guard (lane a b 17) 0 := by
  have u := (packed a b).after 17 (m:=41) (by decide)
  have v := one_left a b e
  rw [lane]
  constructor
  · intro y l
    by_cases g : y< -13
    · rw [Cut.baseRun (base a b) 17 _ (by omega)]
      exact same (by omega)
    let j : Fin 19 := ⟨(y+13).toNat,by omega⟩
    have q := u j.val (by omega)
    rw [show -30+↑(17:Nat)+↑j.val=y by unfold j;dsimp;omega] at q
    rw [←q,v.2 j]
    exact same (by unfold j;dsimp;omega)
  rw [Cut.chip u (r:=19) (by decide) (by decide)]
  exact v.1

theorem guard (e : a≠b) (t : Nat) : Latch.Guard (lane a b (17+t)) (t%11) := by
  rw [lane,run_add];exact (gate e).keep t

private theorem ticks : ∀a b : Bool,∀i : Fin 17,sample a b i.val 2=clock i.val := by
  decide +kernel

theorem before (a b : Bool) (h : t<17) : Latch.beat (lane a b) t=clock t := by
  rw [Latch.beat,exact_sample _ _ (by omega) (by decide) (by decide)]
  exact ticks a b ⟨t,h⟩

theorem single (h : a≠b) : Quiet (Latch.beat (lane a b)) := by
  intro t
  by_cases e : t<17
  · exact before _ _ e
  obtain ⟨k,rfl⟩ : ∃k : Nat,t=17+k := ⟨t-17,by omega⟩
  rw [Latch.beat,(guard h k).1 _ (by decide),clock]
  exact same (by omega)

theorem stop : Hit (Latch.beat (lane false false)) 17 := by
  refine ⟨fun t e => before _ _ e,?_,by decide,by decide,by decide⟩
  rw [Latch.beat,exact_sample _ _ (by decide) (by decide) (by decide)]
  decide +kernel

theorem horizontal : First (fun t => Full.detector.fires (lane false false t)) 16 := by
  constructor
  · dsimp only
    rw [Full.panel,exact_sample _ _ (by decide) (by decide) (by decide),
      exact_sample _ _ (by decide) (by decide) (by decide),
      exact_sample _ _ (by decide) (by decide) (by decide)]
    decide +kernel
  intro t l h
  have g : Latch.localStep (lane false false) := fun _ => rfl
  exact stop.first.2 (t+1) (by omega) (g.observed h)

theorem quiet (h : true ∈ [a,b]) : Quiet (Latch.beat (lane a b)) := by
  by_cases e : a=b
  · subst b
    cases a
    · simp at h
    exact both.wait
  exact single e

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Twin
