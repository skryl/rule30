import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartBranch

/-!
The four command slots admit arbitrary choices. For any fixed
script, the three literal initial sites range over all eight
register states, with no change to the rest of the row. The
entire displayed machine returns in at most sixteen polls.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart
open Packet (Has)
open Ruler (frame)
set_option maxHeartbeats 3800000
set_option maxRecDepth 7600

def script (a b c d : Bool) : Script :=
  ⟨a.toNat+2*b.toNat+4*c.toNat+8*d.toNat,by
    cases a <;> cases b <;> cases c <;> cases d <;> decide⟩
def load (p : Script) (h d l : Bool) : Reg := ⟨p,l,d ^^ mask (panel p) l,h⟩

theorem spell : ∀a b c d : Bool,
    let p := script a b c d
    p.val.testBit 0=a ∧ p.val.testBit 1=b ∧ p.val.testBit 2=c ∧ p.val.testBit 3=d :=
  by decide +kernel

theorem digits (p : Script) (h d l : Bool) :
    let z := board (load p h d l)
    z 6=h ∧ z 7=d ∧ z 8=l := by
  have a : ∀p : Script,∀h d l : Bool,
      let v := (load p h d l).seed
      v.testBit 0=h ∧ v.testBit 1=d ∧ v.testBit 2=l := by decide +kernel
  exact a _ _ _ _

theorem free (p : Script) (h d l h' d' l' : Bool) (i : Int) (x : i≠6) (y : i≠7) (w : i≠8) :
    board (load p h d l) i=board (load p h' d' l') i := by
  simp only [board]
  split
  · rfl
  split
  · have a : ∀p : Script,∀h d l : Bool,(load p h d l).seed >>> 3=panel p >>> 3 :=
      by decide +kernel
    have q := congrArg (fun v : Nat=>v.testBit ((i-6).toNat-3))
      ((a p h d l).trans (a p h' d' l').symm)
    dsimp only at q
    rwa [Nat.testBit_shiftRight,Nat.testBit_shiftRight,
      show 3+((i-6).toNat-3)=(i-6).toNat by omega] at q
  rfl

theorem all (s : Reg) : ∃h d l,load s.script h d l=s := by
  exact ⟨s.hi,s.dir ^^ mask (panel s.script) s.lo,s.lo,by simp [load]⟩

theorem limit (s : Reg) : exec s 16=s := by
  rcases s with ⟨p,l,d,a⟩
  revert p l d a
  decide +kernel

theorem periodic (s : Reg) (k : Nat) :
    Agree (frame (board s) (time (k+16))) (frame (board s) (time k)) 6 := by
  intro i r
  have h := returns s (k+16)
  rw [execAdd,limit] at h
  exact (h i r).trans (returns s k i r).symm

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart
