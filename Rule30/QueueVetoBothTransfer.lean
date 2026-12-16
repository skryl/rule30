import Rule30.QueueVetoBothWall

/-! For either, both or neither input intervention, the same
Tidepool receiver delivers the post-edit signal. The altered
experiments use exactly the indicated single-site edits. -/
namespace Rule30.QueueVeto.Both
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Penta.Match.Tide (Lane Drives)
open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)
open Pin.Passage (Verdict)
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
open Center (word_bit)
open Center.Reverse (short)
open Pin.Passage (witness splice)

def pastA (x : Row) (o : Int) (i : Bool) := run (touch x 512 (↑A+o) i) 5
def pastB (x : Row) (o : Int) (i j : Bool) := run (touch (pastA x o i) 763 (↑B+o) j) 7

def final (x : Row) (o : Int) (i j : Bool) := run (pastB x o i j) (date-1287)

variable {x y z : Row} {i j : Bool}

theorem resetA (p : Tidepool.Pool x) (i : Bool) : Tidepool.Pool (pastA x 0 i) :=
  fresh p (by decide) (by decide) i

theorem resetB (p : Tidepool.Pool x) (i j : Bool) : Tidepool.Pool (pastB x 0 i j) :=
  fresh (resetA p i) (by decide) (by decide) j

theorem afterA (z : Row) (i : Bool) :
    Coupled z 517 (pastA (Tidepool.input z) 0 i) (pastA (Tidepool.install date z) shift i) := by
  have e := (coupled z).intervene (d:=512) (k:=5) (a:=↑A)
    (Tidepool.pool z) (by decide) (by decide) (by decide) i
  simpa only [pastA,Int.add_zero] using e

theorem afterB (z : Row) (i j : Bool) :
    Coupled z 1287 (pastB (Tidepool.input z) 0 i j) (pastB (Tidepool.install date z) shift i j) := by
  have e := (afterA z i).intervene (d:=763) (k:=7) (a:=↑B)
    (resetA (Tidepool.pool z) i) (by decide) (by decide) (by decide) j
  simpa only [pastB,Int.add_zero] using e

theorem linked (z : Row) (i j : Bool) :
    Coupled z date (final (Tidepool.input z) 0 i j) (final (Tidepool.install date z) shift i j) :=
  (afterB z i j).flow (n:=date-1287) (resetB (Tidepool.pool z) i j) (by decide) (by decide)

theorem Coupled.port (h : Coupled z date x y) : Pin.Port y (Pin.place date) := by
  have q := Pin.cover (Tidepool.input z) date 6
  rw [←Tidepool.constructed z opening] at q
  have l (a : Int) (b : a<Pin.place date) : y a=run (Tidepool.install date z) date a := by
    have e := h.lower (a-shift) (by unfold shift Pin.shift boundary;omega)
    rwa [Int.sub_add_cancel] at e
  constructor
  · intro k r
    rw [l k (by omega),q.1 k r]
  rw [←q.2]
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases v : k<9
  · rw [word_bit _ _ v,word_bit _ _ v,l _ (by omega)]
  have d := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt v)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) d),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) d)]

theorem Coupled.endBit (h : Coupled z date x y) : y (Pin.place date)=x 6 := by
  have e := h.upper 6 (by unfold boundary;omega)
  rwa [show 6+shift=Pin.place date by unfold shift Pin.shift;omega] at e

def model (x : Row) (t : Nat) (a : Int) (b : Bool) := if b then witness x t a else x

theorem resume (x : Row) (t : Nat) (a : Int) (b : Bool) :
    run (model x t a b) t=touch x t a b := by
  cases b
  · rfl
  exact splice ..

def second (x : Row) (i j : Bool) := touch (pastA x shift i) 763 (↑B+shift) j
def witnessRow (x : Row) (i j : Bool) :=
  model (model x 512 (↑A+shift) i) 1280 (↑B+shift) j

theorem spliceB (x : Row) (i j : Bool) : run (witnessRow x i j) 1280=second x i j := by
  have h : run (model x 512 (↑A+shift) i) 1280=run (pastA x shift i) 763 := by
    rw [show 1280=512+(5+763) by decide,run_add,resume,run_add,pastA]
  rw [witnessRow,resume,touch,h]
  unfold second touch
  unfold veto
  simp only [h]

theorem spliceEnd (x : Row) (i j : Bool) : run (witnessRow x i j) date=final x shift i j := by
  unfold final pastB
  rw [←run_add,show date=1280+(7+(date-1287)) by decide,run_add,spliceB]
  rfl

end Rule30.QueueVeto.Both
