import Rule30.BobbinLogicReturnRaceTimer

/-! Both timers and the accumulator on one source orbit. If both
timers are positive the counter gains two and both times decrease.
The winner hands the entire counter to its chosen unary program. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Race
open Drift (Sends Wait flat)
open Action (act below)
open Reel (ticks)
set_option Elab.async false

def register (x : Nat) := ticks 1 x++[0]

def state (u v : Tape) (x i j : Nat) : State :=
  ⟨4,timer false u i++timer true v j++register x⟩

theorem grow (x : Nat) : Wait 6 (register x) (register (x+2)) := by
  have h : Wait 6 [0] (register 2) := by apply Reel.sound;decide +kernel
  have k : Wait 6 (ticks 1 x) (ticks 1 x) := by
    apply Reel.copies
    apply Reel.sound
    decide +kernel
  rw [register,register,Reel.ticks_add,List.append_assoc]
  exact k.join h

theorem step (u v : Tape) (x i j : Nat) :
    turns (state u v x (i+1) (j+1)) 6=state u v (x+2) i j := by
  have g := ((peel false u i).join (peel true v j)).join (grow x)
  have h := Scale.closes (p:=4) (q:=4) (i:=flat 6)
    (a:=(state u v x (i+1) (j+1)).ones) (by
      rw [show act (state u v x (i+1) (j+1)).ones (flat 6)=flat 6 from g.1];rfl)
  rw [show below (state u v x (i+1) (j+1)).ones (flat 6)=(state u v (x+2) i j).ones
    from g.2] at h
  exact h

theorem run (u v : Tape) (x i j k : Nat) :
    turns (state u v x (i+k) (j+k)) (6*k)=state u v (x+2*k) i j := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [show 6*(k+1)=6+6*k by omega,turns.add,Nat.add_succ,Nat.add_succ,step,ih]
    rw [show x+2+2*k=x+2*(k+1) by omega]

theorem read (b : Bool) (x : Nat) :
    Sends (aim b) (register x) (answer b) (Scale.unary x) := by
  have h : Sends (aim b) [1] (aim b) [4] := by
    apply Reel.sound
    cases b <;> decide +kernel
  have z : Sends (aim b) [0] (answer b) [] := by
    apply Reel.sound
    cases b <;> decide +kernel
  have q := (Reel.copies h x).join z
  rw [List.append_nil] at q
  exact q

theorem exit {u w : Tape} {b : Bool} (h : Sends (enter b) u (aim b) w) (x : Nat) :
    turns ⟨4,u++register x⟩ 6=Scale.start w x := by
  have g := h.join (read b x)
  have z := Scale.closes (p:=4) (q:=4) (i:=enter b)
    (a:=u++register x) (by rw [g.1];cases b <;> rfl)
  rw [g.2,show (enter b).length=6 by cases b <;> rfl] at z
  exact z

theorem before (u v : Tape) (x i j : Nat) (e : i<j) :
    turns (state u v x i j) (6*i+6)=Scale.start u (x+2*i) := by
  have a := run u v x 0 (j-i) i
  rw [Nat.sub_add_cancel (Nat.le_of_lt e),Nat.zero_add] at a
  rw [turns.add,a,show j-i=(j-i-1)+1 by omega]
  exact exit (winLeft _ _ _) _

theorem after (u v : Tape) (x i j : Nat) (e : j<i) :
    turns (state u v x i j) (6*j+6)=Scale.start v (x+2*j) := by
  have a := run u v x (i-j) 0 j
  rw [Nat.sub_add_cancel (Nat.le_of_lt e),Nat.zero_add] at a
  rw [turns.add,a,show i-j=(i-j-1)+1 by omega]
  exact exit (winRight _ _ _) _

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Race
