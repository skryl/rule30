import Rule30.BobbinLogicTailSwitchLive

/-! An unbounded unary length can supply the first selector. A single
common layout takes n highs of residue 0 on the left and four copies
of that count on the right. No other field depends on n. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Switch.Count
open Drift (Sends)
open Action (rep)
set_option Elab.async false
set_option maxRecDepth 18000

def start := front ++ before false
def released := front ++ after false
def joiner : Tape := [0,0,0,0,1,4,4,4,2,4,2,1,4,4,0,0,0,0,1,1,1]

theorem next : Sends released joiner start [] := by
  refine reduce (by decide) (by decide) ?_
  apply Reel.sound
  decide +kernel

theorem five : Sends start (Reel.ticks 0 5) start [] := by
  apply Reel.sound
  decide +kernel

theorem release : Sends released (Reel.ticks 0 5) released [] := by
  apply Reel.sound
  decide +kernel

private theorem blocks {p : Tape} (h : Sends p (Reel.ticks 0 5) p []) (k : Nat) :
    Sends p (Reel.ticks 0 (5*k)) p [] := by
  have a : rep [] k=[] := by
    induction k with
    | zero => rfl
    | succ k ih => rw [rep,List.nil_append,ih]
  have z := Scale.copies h k
  rw [a] at z
  rw [Reel.ticks,rep.mul]
  exact z

def count (k : Nat) (b : Bool) := 5*k+b.toNat

theorem take (k : Nat) (b : Bool) :
    Sends start (Reel.ticks 0 (count k b)) (front++before b) [] := by
  have z : Sends start (Reel.ticks 0 b.toNat) (front++before b) [] := by
    apply Reel.sound
    cases b <;> decide +kernel
  rw [count,Reel.ticks,rep.add]
  exact (blocks five k).join z

theorem give (k : Nat) (b : Bool) :
    Sends (front++after b) (Reel.ticks 0 (4 * count k b)) released [] := by
  have z : Sends (front++after b) (Reel.ticks 0 (4*b.toNat)) released [] := by
    apply Reel.sound
    cases b <;> decide +kernel
  rw [show 4 * count k b=4*b.toNat+5*(4*k) by unfold count;omega,Reel.ticks,rep.add]
  exact z.join (blocks release (4*k))

def units (n : Nat) (w : Tape) := Reel.ticks 0 n ++ body w ++ Reel.ticks 0 (4*n) ++ joiner

theorem counted {w z : Tape} {b : Bool} (k : Nat) (h : Sends (route b) w (route b) z) :
    Sends start (units (count k b) w) start z := by
  simpa only [List.nil_append,List.append_nil] using
    (((take k b).join (through h)).join (give k b)).join next

def install (n : Nat) (f : Op) (c : Code) (w : Data) :=
  units n (issue f c w) ++ Drift.convert start (start.tail++[4]) c.clock

theorem first (k : Nat) (b : Bool) (f : Op) (c : Code) (w : Data) :
    turns ⟨4,install (count k b) f c w⟩ 22 = machine c (f b) (transform b w) := by
  have g := (counted k (issue_ok b f c w)).join
    (Drift.realizes start (start.tail++[4]) c.clock (by rfl))
  have t := Scale.closes (p:=4) (q:=4) (i:=start) (a:=install (count k b) f c w)
    (by rw [install,g.1];rfl)
  rw [install,g.2] at t
  exact t

theorem follow (k : Nat) (b : Bool) (f : Op) (u v : List Op) (w : Data) :
    let x := Energy.literal 4 (install (count k b) f (compile (u++v)) w)
    let p := execute u (f b) (transform b w)
    read x (stamp x (22+22*u.length)) = machine (compile v) p.1 p.2 := by
  dsimp only
  rw [Fifo.exact,Energy.install,turns.add,first,checkpoint]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Switch.Count
