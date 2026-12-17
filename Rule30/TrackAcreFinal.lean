import Rule30.TrackAcreScope

/-! Entry point. The physical state at tick 44 holds a complete
Y snapshot. Evolving that row alone produces the next X stream.
The observer never feeds a value or a branch back to the orbit. -/
namespace Rule30.TrackAcre
open Stage
open HiddenTile.Ivy.Fifo (Word)
open Watched.Control.Seven.Edge.Sound.RelayGate
open DoubleRelay.Bobbin
set_option Elab.async false

def readX (y : Row) (m i : Nat) :=
  TrackRibbon.last.map (TrackRibbon.probe (TrackRibbon.frameAt y 319 (count m) (index i)))

def result (y : Row) (m : Nat) : Nat → Nat → Word
  | _,0 => []
  | i,k+1 => TrackBrake.trim (readX y m i) ++ result y m (i+1) k

theorem from_Y (x : Row) (m i k : Nat) :
    result (run x 44) m i k=(trace x (count m) i k).2.2 := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have t : 319≤Fold.letter (index i) := Nat.le_trans (by decide) (time i).2
    have q : TrackRibbon.frameAt (run x 44) 319 (count m) (index i)=
        TrackRibbon.frameAt x 275 (count m) (index i) := by
      funext z
      rw [TrackRibbon.frameAt,TrackRibbon.frameAt,←run_add,
        show 44+(Fold.letter (index i)-319)=Fold.letter (index i)-275 by omega]
    rw [result,readX,q,ih,trace,TrackRibbon.add,channel]

theorem read_sites (y : Row) (m i : Nat) :
    let r := readout y Y m i
    let b := readX y m i
    b.length=8 ∧ (b[0]?,b[1]?,b[4]?)=(some r.2.1,some r.2.2.1,some r.2.2.2) := by
  have l : waitFor Y i=Fold.letter (index i)-319 := by
    rw [waitFor,atTick,clock,issue,Nat.sub_sub]
  have q (p : Int) :
      TrackRibbon.probe (TrackRibbon.frameAt y 319 (count m) (index i)) (3,p)=
        run y (waitFor Y i+3) (port (count m) i+p) := by
    unfold TrackRibbon.probe TrackRibbon.frameAt
    rw [l,port,run_add,Recurrent.translate]
    dsimp only
    rw [show ∀z : Int,p-1 - -(z+1)=z+p by intro;omega]
  refine ⟨rfl,?_⟩
  change (some (TrackRibbon.probe (TrackRibbon.frameAt y 319 (count m) (index i)) (3,2)),
    some (TrackRibbon.probe (TrackRibbon.frameAt y 319 (count m) (index i)) (3,0)),
    some (TrackRibbon.probe (TrackRibbon.frameAt y 319 (count m) (index i)) (3,1)))=_
  rw [q,q,q,Int.add_zero]
  dsimp only [readout]

def observe (x : Row) (m : Nat) : TrackRibbon.Triple :=
  let y := run x 44
  let pair := snapshot (run x 40) y m 0 m
  (pair.1,pair.2,result y m 0 m)

theorem exact_tapes (w : Word) :
    observe (code.row w) w.length=TrackRibbon.sourceTapes (TrackRibbon.input (basis w) false) := by
  dsimp only [observe]
  rw [from_Y,measured,simultaneous]
  rfl

end Rule30.TrackAcre
