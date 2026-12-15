import Rule30.CompassQueueFlareRunwaySimulation

/-! Address and activity proofs for all nine diagnostic cells.
The two simultaneous sites on the missed command on 10 are
the current zero and the already written one. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway
open Fast (Clock)
open Duet (Site located)
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)

def branch := Tape.pair true false
def q := clock branch

theorem taps : q.tap 1=74 ∧ q.tap 4=66 ∧ q.tap 7=60 := by
  refine ⟨firstTap _,pairTap true false,?_⟩
  exact q.locate ((upper branch).higher 18) 7 (by
    rw [show q.P=2 from rfl];decide +kernel)

set_option maxRecDepth 12000 in
theorem childTap : q.tap 10=50 := by
  exact q.locate ((upper branch).higher 8) 10 (by
    rw [show q.P=2 from rfl];decide +kernel)

theorem singletonSites :
    let c := clock (.single true)
    Site c 0 0 0 74 ∧ Site c 49 3 98 164 := by
  let c := clock (.single true)
  have e : c.tap 4=66 := c.locate ((upper _).higher 24) 4 (by
    rw [show c.P=2 from rfl];decide +kernel)
  have a : c.E+49=launch 3 [true] := rfl
  refine ⟨located (q:=c) (n:=0) (j:=0) (w:=[]) rfl rfl ?_,
    located (q:=c) (n:=49) (j:=3) (w:=[]) a rfl ?_⟩
  · rw [show c.tap (0+1)=74 from firstTap _]
    rfl
  rw [show 3+1=4 from rfl,e]
  rfl

theorem directSites :
    Site (clock (.pair false true)) 3 3 6 69 ∧
    Site (clock (.pair true true)) 385 3 770 836 := by
  have a : (clock (.pair false true)).E+3=launch 3 [true] := rfl
  have b : (clock (.pair true true)).E+385=launch 3 [true,true] := rfl
  refine ⟨located a rfl ?_,located b rfl ?_⟩ <;> rw [show 3+1=4 from rfl,pairTap] <;> rfl

theorem descentSites :
    Site q 0 0 0 74 ∧ Site q 409 6 818 878 ∧ Site q 3545 9 7090 7140 := by
  have a : q.E+0=launch 0 [true,false] := rfl
  have b : q.E+409=launch 6 [true] := rfl
  have c : q.E+3545=launch 9 [true] := rfl
  refine ⟨located a rfl ?_,located b rfl ?_,located c rfl ?_⟩
  · rw [show 0+1=1 from rfl,taps.1];rfl
  · rw [show 6+1=7 from rfl,taps.2.2];rfl
  rw [show 9+1=10 from rfl,childTap];rfl

set_option maxRecDepth 5000 in
theorem intermediate :
    q.parse (q.row 385) 3 [false,true]=true ∧ ¬q.Mark 2 1 (q.row 385) ∧
    q.tap 4+↑(770:Nat)=836 ∧ q.tap 7+↑(770:Nat)=830 ∧
    run (start branch) 770 836=true ∧ run (start branch) 770 830=true ∧
    (current branch 1).tape=[false,true] ∧ (current branch 2).tape=[true] ∧
    (current branch 3).tape=[true] := by
  have e : q.E+385=launch 3 [false,true] := rfl
  refine ⟨(q.parsed e ..).mpr ⟨rfl,rfl⟩,?_,?_,?_,?_,?_,rfl,rfl,rfl⟩
  · rintro ⟨j,w,_,h⟩
    have p := ((q.parsed e ..).mp h).2
    simp at p
  · rw [taps.2.1];rfl
  · rw [taps.2.2];rfl
  · exact ((upper branch).run 770 24).trans (by decide +kernel)
  exact ((upper branch).run 770 18).trans (by decide +kernel)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway
