import Rule30.FourCore

/-!
A 452-cell word whose one variable digit changes its traversal
time by 24 ticks. At the end, the same four-bit state and the
entire higher stream are ready, regardless of that digit.
-/
namespace Rule30.Four
open Packet Plan.Packed Stride
open Diamond (Digits)

structure Staged (r : Row) (j : Int) (v : Bool) (p : Digits) : Prop where
  header : Has r (j+452) 4 8
  timer : Has r j 452 (timerCode v)
  tape : ∀ k, Has r (reader.start j k) 500 (code (p k))

namespace Timer
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

def steps (v : Bool) := if v then
    parse "1333333333333133313333333133133133333333333333333333333333333331333313333333333333313333333333333133133133313333331331"
  else List.replicate 100 true

def block (b v : Bool) := join 1 500 (code b) (join 1 452 (timerCode v) 8)

theorem speed (v : Bool) : elapsed (steps v)=lag v := by decide +revert +kernel

theorem near (b v : Bool) :
    checkSteps (join 1 500 (code b) 8) 504 956 (block b v) (steps v)=true := by
  decide +revert +kernel

theorem next (a b v : Bool) :
    agree 500 (evolve (join 1 500 (code a) (join 1 500 (code b) (timerCode v)))
      (lag v)) (code a)=true := by decide +revert +kernel

theorem far (a b c v : Bool) :
    agree 500 (evolve (join 1 500 (code a) (join 1 500 (code b) (code c)))
      (lag v)) (code a)=true := by decide +revert +kernel

end Timer
variable {r : Row} {j : Int} {v : Bool} {p : Digits}

theorem Staged.window (h : Staged r j v p) :
    Has r (j-500) 956 (Timer.block (p 0) v) := by
  have a := h.timer.append (m:=4) (b:=8) h.header
  have e : Has r (j-500) 500 (code (p 0)) := h.tape 0
  exact e.append (m:=456) (b:=join 1 452 (timerCode v) 8)
    (by rw [show j-500+↑(500:Nat)=j by omega];exact a)

private theorem neighbor (j : Int) (k : Nat) :
    reader.start j (k+1)+↑(500:Nat)=reader.start j k := by
  change j-500*(↑(k+1)+1)+500=j-500*(↑k+1)
  omega

theorem Staged.finish (h : Staged r j v p) :
    Ready (run r (lag v)) (j+↑(lag v)) true p := by
  have z := sound h.window (Timer.near _ _)
  rw [Timer.speed] at z
  have pair := Has.split (n:=500) (m:=4) (a:=code (p 0)) (b:=8) z
  constructor
  · rw [show j+↑(lag v)=j-500+↑(lag v)+↑(500:Nat) by omega]
    exact pair.2
  intro k
  rw [show reader.start (j+↑(lag v)) k=reader.start j k+↑(lag v) by
    change j+↑(lag v)-500*(↑k+1)=j-500*(↑k+1)+↑(lag v);omega]
  cases k with
  | zero => exact pair.1
  | succ k =>
    cases k with
    | zero =>
      have a := (h.tape 0).append (m:=452) (b:=timerCode v)
        (by rw [show reader.start j 0+↑(500:Nat)=j by change j-500+500=j;omega]
            exact h.timer)
      have b := (h.tape 1).append (m:=952) (b:=join 1 500 (code (p 0)) (timerCode v))
        (by rw [neighbor];exact a)
      exact (b.after (m:=500) (lag v) (by cases v <;> decide)).replace
        (Nat.le_refl _) (Timer.next _ _ _)
    | succ k =>
      have a := (h.tape (k+1)).append (m:=500) (b:=code (p k))
        (by rw [neighbor];exact h.tape k)
      have b := (h.tape (k+2)).append (m:=1000) (b:=join 1 500 (code (p (k+1))) (code (p k)))
        (by rw [neighbor];exact a)
      exact (b.after (m:=500) (lag v) (by cases v <;> decide)).replace
        (Nat.le_refl _) (Timer.far _ _ _ _)

end Rule30.Four
