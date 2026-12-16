import Rule30.FlareScrubSeed

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Scrub
open Fast (Top Clock)
open Binary (age parse Move State)
open Focus.Path (live state)
open Ruler (frame)
open Pulse (Word)
set_option Elab.async false
open Repeat (loop tape date ongoing marked firstSteps)

abbrev row (l a : Bool) := run (seed l a) 5

private theorem strip (l a m b : Bool) {d w : Nat}
    (f : Rounds.walk (fuel l a) 5 ^^^ Rounds.walk (fuel m b) 5=(2^w-1) <<< d)
    (i : Int) : row l a i≠row m b i ↔ 9+↑d≤i ∧ i<9+↑d+↑w := by
  by_cases g : i<9
  · have h (p q : Bool) : row p q i=bit (47+39*5+(i-9)) :=
      ((ready p q).prefix 5 (by decide)).1 i g
    rw [h,h];simp [show ¬9+↑d≤i by omega]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=site 0+↑j :=
    ⟨(i-9).toNat,by unfold site;omega⟩
  have e := congrArg (fun z : Nat => z.testBit j) f
  dsimp only at e
  rw [Nat.testBit_xor,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one] at e
  rw [row,row,Rounds.path (ready l a) (full l a) (by decide) j,
    Rounds.path (ready m b) (full m b) (by decide) j,
    show ∀ u v : Bool,u≠v ↔ (u ^^ v)=true by decide,e,Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_true_eq]
  unfold site;omega

theorem outgoing (i : Int) :
    row false true i≠row false false i ↔ 175≤i ∧ i<181 :=
  strip false true false false (d:=166) (w:=6) (by decide +kernel) i

theorem removed (i : Int) :
    row true true i≠row false true i ↔ 175≤i ∧ i<179 :=
  strip true true false true (d:=166) (w:=4) (by decide +kernel) i

theorem kept (i : Int) :
    row true true i≠row false false i ↔ 179≤i ∧ i<181 :=
  strip true true false false (d:=170) (w:=2) (by decide +kernel) i

/-- Replace the entire half line strictly west of the next head ray. -/
def drop : Row := fun i => if i<179 then row false false i else row false true i

theorem scrubbed : drop=row true true := by
  funext i
  rw [drop]
  split
  · exact (Classical.byContradiction fun e => absurd ((kept i).mp e) (by omega)).symm
  exact (Classical.byContradiction fun e => absurd ((removed i).mp e) (by omega)).symm

theorem restored (t : Nat) : run drop t=run (seed true true) (5+t) := by
  rw [scrubbed,row,run_add]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Scrub
