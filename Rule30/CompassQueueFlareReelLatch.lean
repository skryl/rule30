import Rule30.CompassQueueFlareReelSerialResult
import Rule30.CompassQueueFlareReelFullResult

/-! A stationary two-pair tail for (00,01). Its four-site decoder has no retained width, count, history or intervention flags. Controls change only the current high head at site 9. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Latch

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

def Pool (f : Nat → Row) := ∀ t : Nat,∀ y : Int,y≤117 → f t y=bit (38+y+39*↑t)
def beat (f : Nat → Row) (t : Nat) := f t 2

/-- At a contact, 4 marks empty, 3 marks the low phase, 7 indicates one remaining
pair rather than two, and 9 is the unmodified or written head in the high phase. -/
def decode (x : Row) : Cfg :=
  if x 4 then low []
  else if x 3 then low (if x 7 then [false,true] else [false,true,false,true])
  else high (x 9 :: if x 7 then [] else [false,true])

def start (d : Nat) := 6+11*d
def early (d : Nat) := start d+1
def lowAt (d k : Nat) := start d+22*(k+1)
def late (d k : Nat) := lowAt d k+3
def change (f : Nat → Row) (u t : Nat) : Row :=
  if t<u then f t else run (Copy.flip (f u) 9) (t-u)
def once (f : Nat → Row) (d : Nat) := change f (early d)
def twice (f : Nat → Row) (d k : Nat) := change (once f d) (late d k)

theorem edit (f : Nat → Row) (s : Nat) : change f s s=Copy.flip (f s) 9 := by
  simp [change,run]

theorem before (f : Nat → Row) (l : t<s) : change f s t=f t := by rw [change,if_pos l]
theorem after (f : Nat → Row) (s t : Nat) :
    change f s (s+t)=run (Copy.flip (f s) 9) t := by
  rw [change,if_neg (by omega),Nat.add_sub_cancel_left]

theorem onward (f : Nat → Row) (l : s≤t) :
    change f s (t+1)=Rule30.step (change f s t) := by
  rw [change,if_neg (by omega),change,if_neg (by omega),show t+1-s=t-s+1 by omega,run]

theorem Pool.wait (h : Pool f) : Quiet (beat f) := by intro t;exact h t 2 (by decide)
theorem Pool.low (h : Pool f) (d : Nat) :
    decode (f (start d))=Reel.low [false,true,false,true] ∧ f (start d) 8=false := by
  rw [decode,h _ _ (by decide),h _ _ (by decide),h _ _ (by decide),h _ _ (by decide),
      h _ _ (by decide),same (j:=38+4+39*6) (by unfold start;omega),
      same (i:=38+3+_) (j:=38+3+39*6) (by unfold start;omega),
      same (i:=38+7+_) (j:=38+7+39*6) (by unfold start;omega),
      same (i:=38+8+_) (j:=38+8+39*6) (by unfold start;omega)]
  exact ⟨rfl,rfl⟩

theorem Pool.high (h : Pool f) (d : Nat) :
    decode (f (early d))=Reel.high [true,false,true] ∧ f (early d) 9=true ∧
    decode (once f d (early d))=Reel.high [false,false,true] ∧ once f d (early d) 9=false := by
  rw [once,edit,decode,decode]
  simp only [Copy.flip,Int.reduceEq,Bool.false_eq_true,if_false,if_true]
  rw [h _ _ (by decide),h _ _ (by decide),h _ _ (by decide),h _ _ (by decide),
      same (j:=38+4+39*7) (by unfold early start;omega),
      same (i:=38+3+_) (j:=38+3+39*7) (by unfold early start;omega),
      same (i:=38+7+_) (j:=38+7+39*7) (by unfold early start;omega),
      same (i:=38+9+_) (j:=38+9+39*7) (by unfold early start;omega)]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Latch
