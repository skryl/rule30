import Rule30.MovingReelBobbinExchange
import Rule30.CompassGrowthCounterRaceRead

/-!
A passive position reader reconstructs the actual compressed source
FIFO during the comparison. The halt detector uses no position reader.
At the veto read, the very same eastward scan recovers the two
different successor FIFOs from their one-bit-related rows.
-/
namespace Rule30.MovingReel.Peel
open ForwardLoom.Bobbin.Fifo
open ForwardLoom.Bobbin.Fifo.Depth (escaped)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates

def snapshot (z : Row) (d : Nat) := (Race.read z d).map fun c => pairAt c.x c.y

theorem generationRow {i j n : Nat} (a : n≤i) (b : n≤j) (d : Nat) :
    snapshot (run (Race.seed i j) (286*n)) d=
      if 44+286*(i-n)≤d ∧ 14+143*(j-n)≤d then some (queue i j n) else none := by
  rw [snapshot,Race.readY a b,(reads a b).1]
  split <;> rfl

theorem haltingRow {i j : Nat} (a : j≤i) (d : Nat) :
    snapshot (run (Race.seed i j) (286*j+26)) d=
      if 18+286*(i-j)≤d then some (queue i j j) else none := by
  rw [snapshot,←Race.due,Race.readHalt a,(reads a (Nat.le_refl _)).1,Nat.sub_self]
  split <;> rfl

def contact (z : Row) (d : Nat) :=
  (Race.edgeAt (fun k=>Race.outsideAt z 12 (12+↑k)) d).map fun r =>
    let n := (r+25)/143-1
    if z 11 then State.mk 4 (escaped (right n)) else simple n

theorem choose {i j : Nat} (h : i<j) (d : Nat) :
    contact (run (Race.seed i j) (Race.change i)) d=
      (if 143*(j-i)≤d+25 then some (queue i j (i+1)) else none) ∧
    contact (run (Race.upper j) (Race.change i)) d=
      (if 143*(j-i)≤d+25 then some (other j (i+1)) else none) := by
  let m := 143*(j-i)-25
  let s := run (Race.seed i j) (Race.change i)
  let u := run (Race.upper j) (Race.change i)
  have f (z : Row) (a : ∀k:Int,11<k → z k=s k) :
      Race.edgeAt (fun k=>Race.outsideAt z 12 (12+↑k)) d=
        if 143*(j-i)≤d+25 then some m else none := by
    have t := Race.residual h
    have p : Race.outsideAt z 12 (12+↑m)=true := by
      rw [Race.outsideAt,a _ (by omega),
        show (12:Int)+↑m=143*↑(j-i:Nat)-13 by unfold m;omega]
      exact decide_eq_true t.high
    have q (k : Nat) (l : k<m) : Race.outsideAt z 12 (12+↑k)=false := by
      rw [Race.outsideAt,a _ (by omega)]
      exact decide_eq_false (fun g => g (t.wall _ (by omega) (by unfold m at *;omega)))
    rw [Race.firstAt (v:=fun k=>Race.outsideAt z 12 (12+↑k)) p q]
    by_cases g : m≤d
    · rw [if_pos g,if_pos (by unfold m at *;omega)]
    rw [if_neg g,if_neg (by unfold m at *;omega)]
  have b : ∀k:Int,11<k → u k=s k :=
    fun k l => (Race.above i j (Race.change i) (by unfold Race.right;omega)).symm
  rw [contact,contact,f s (fun _ _=>rfl),f u b,(diverge h).2.1,(diverge h).2.2]
  by_cases g : 143*(j-i)≤d+25
  · simp only [if_pos g,Option.map,(switched h).2.1,(switched h).1,if_true,
      show (m+25)/143-1=j-i-1 by unfold m;omega]
    exact ⟨True.intro,rfl⟩
  simp only [if_neg g,Option.map,and_self]

end Rule30.MovingReel.Peel
