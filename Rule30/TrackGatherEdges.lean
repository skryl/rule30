import Rule30.TrackGatherGate

/-! Different inputs still have different initial rows.
The panel keeps the surrounding letters. The free bit determines
the receiver voltage and hence is also encoded in the initial row. -/
namespace Rule30.TrackGather
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal hiding start period
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track hiding address
open TrackBeacon (Word tip queue)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 45000
open TrackSync (Good payload table size index address pin start duration)

open TrackReturn (Batch floorTime jump depth)
open TrackSync (origin period message words)

open TrackSync (Last edge endOf)
open Queue.Flare.Focus (rawOrigin)
variable {h : Nat} (v : Batch h) (b : Bool) (m n : Nat)

theorem edgeWidth : (message (v.word false)).length=TrackSync.width h := by
  have l : (v.word false).length=size h := (v.allowed false).1
  rw [message,List.length_append,l];rfl

private theorem agedRow (q : Clock) (r : Nat) : (Queue.Flare.Focus.age q r).x=q.row r := rfl

theorem outer :
    let c := computer v b m n
    Last c.x (c.d+(↑(TrackSync.width h)+1)) := by
  have d : (board v b).d=0 := rfl
  have a : Last (board v b).x (↑(TrackSync.width h)+1) := by
    rw [←edgeWidth v]
    rw [board,agedRow]
    rw [panel,Queue.Flare.Focus.aged,rail,origin]
    exact edge _ _
  have e := endOf (board v b) _ a (by rw [d];omega) (pin h) (capture h m) n _ (power v b)
  dsimp only at e
  rw [d,Int.sub_zero] at e
  exact e

theorem west :
    ∀i<Solo.Gate.bound (capture h m) n,(computer v b m n).x i=Quick.Seven.Library.Steer.wall 0 i :=
  Solo.Gate.lower _ _ _

theorem recover {u : Batch h} {a : Bool} (e : (computer v b m n).x=(computer u a m n).x) :
    v.word b=u.word a := by
  have z := outer v b m n
  dsimp only at z
  rw [e] at z
  have d := z.unique (outer u a m n)
  have same : (computer v b m n).d=(computer u a m n).d := by omega
  have p := recorded v b m n
  have q := recorded u a m n
  dsimp only at p q
  rw [Clock.table,e,edgeWidth,same,mounted] at p
  rw [Clock.table,edgeWidth,mounted] at q
  have f := List.append_cancel_left (p.symm.trans q :
    Queue.Fast.raw table++v.word false=Queue.Fast.raw table++u.word false)
  have r := late v b m n
  rw [e,late] at r
  rw [TrackReturn.Batch.word,TrackReturn.Batch.word] at f
  have l : v.left=u.left := by
    have g := congrArg (List.take (2^h*2)) f
    rw [←v.length,List.take_left,v.length,←u.length,List.take_left] at g
    exact g
  rw [l] at f
  have g := List.cons.inj (List.append_cancel_left f)
  rw [TrackReturn.Batch.word,TrackReturn.Batch.word,l,r,g.2]

end Rule30.TrackGather
