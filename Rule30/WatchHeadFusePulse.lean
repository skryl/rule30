import Rule30.WatchHeadFusePass

/-!
The same nine-bit signal can also be sought anywhere. In that
experiment the first hit on a successful input is always at tick
fifteen. The stationary late writes are a separate result.
-/
namespace Rule30.HeadFuse
open Ruler Packet

theorem localTag (p : Track) (i : Int) (a : (p i).high=true) :
    Has (frame (row p) 15) (ray i-6) 9 port := by
  have f : agree 9 (changed (p i) >>> 202) port=true := by
    generalize p i=b at a ⊢
    cases b;decide +revert +kernel
  have e : Has (frame (row p) 15) (ray i-6) 9 (changed (p i) >>> 202) := by
    intro k l
    rw [Nat.testBit_shiftRight,full _ _ _ (by omega),
      show base i+↑(202+k:Nat)=ray i-6+↑k by unfold base ray;omega]
  exact e.replace (Nat.le_refl _) f

theorem immediate (p : Track) (i : Int) (a : (p i).high=true) :
    signal.present (row p) 15 (ray i+9) ∧
      ∀ t<15,∀ j,¬signal.present (row p) t j := by
  constructor
  · rw [visible,show ray i+9-↑(15:Nat)=ray i-6 by omega]
    exact localTag _ _ a
  intro t h j
  rw [visible]
  exact portClean _ _ h _

theorem everySite (p : Track) :
    signal.eventually (row p) ↔ anywhere.eventually (row p) := by
  rw [firing]
  constructor
  · rintro ⟨t,j,a⟩
    apply Classical.byContradiction
    intro e
    exact noHit p (fun i => by
      cases b : (p i).high with
      | false => rfl
      | true => exact False.elim (e ⟨i,b⟩)) _ _ a
  rintro ⟨i,a⟩
  exact ⟨_,_,(immediate p i a).1⟩

theorem geometry (f : List Bool → List Pair) (u : List Bool) :
    signal.eventually ((install f).row u) ↔ sensor.eventually ((install f).row u) := by
  rw [exact,←literal,installed,source,everySite]

theorem controls (p : Track) (n : Nat) (h : Ready p n) (l : (p n).u=true) :
    let x := visit p n 2
    sensor.fires (run x 13) ↔ ¬sensor.fires (run (put x (!x (-13))) 13) := by
  dsimp only
  conv => lhs;rw [←unchanged (visit p n 2)]
  rw [inserted _ _ h,inserted _ _ h,l]
  cases visit p n 2 (-13) <;> decide

end Rule30.HeadFuse
