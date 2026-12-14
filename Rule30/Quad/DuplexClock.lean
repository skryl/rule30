import Rule30.Quad.DuplexEdit

/-!
The launch positions descend by thirty-six rays each. A sparse sequence
of launch times makes all earlier selected records recur together.
The bound uses only the fixed strict upper tail. It applies to
arbitrary data and remains valid after finite changes below the tail.
-/
namespace Rule30.Quad.Duplex
open Ruler Packet Plan.Packed
open Wave (Fixed)

def level : Nat → Nat
  | 0 => 0
  | n+1 => level n + 2^(36*level n+59)

def epoch (n : Nat) := 22*level n
def slot (n : Nat) := cursor 0 (level n)

variable {i m n : Nat} {x : Row}

theorem level_higher (n : Nat) : level n<level (n+1) := by
  rw [level]
  exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))

theorem level_le (e : i≤n) : level i≤level n := by
  induction e with
  | refl => exact Nat.le_refl _
  | step e ih => exact Nat.le_trans ih (Nat.le_of_lt (level_higher _))

theorem level_lt (e : i<n) : level i<level n :=
  Nat.lt_of_lt_of_le (level_higher _) (level_le e)

theorem level_at_least (i : Nat) : i≤level i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.le_trans (Nat.succ_le_succ ih) (level_higher i)

theorem epoch_le (e : i≤n) : epoch i≤epoch n := Nat.mul_le_mul_left _ (level_le e)

theorem epoch_gap (e : i<n) : epoch i+22≤epoch n := by
  have z := level_lt e
  unfold epoch;omega

theorem slot_order (e : i≤n) : slot n≤slot i := by
  have z := level_le e
  unfold slot cursor;omega

theorem slot_gap (e : i<n) : slot n+36≤slot i := by
  have z := level_lt e
  unfold slot cursor;omega

theorem slot_le (n : Nat) : slot n≤0 := by unfold slot cursor;omega

theorem interval (n : Nat) : epoch (n+1)=epoch n+2^(36*level n+60)*11 := by
  unfold epoch
  rw [level,Nat.mul_add,show 36*level n+60=1+(36*level n+59) by omega,Nat.pow_add 2 1,
    Nat.pow_one,Nat.mul_comm _ 11,←Nat.mul_assoc,show (11:Nat)*2=22 by decide]

theorem reset (h : Fixed x 19 1) (e : i≤m) :
    Fixed x (slot i-41) (epoch m-epoch i) := by
  induction e with
  | refl =>
    intro k _
    rw [Nat.sub_self,origin]
  | @step n e ih =>
    have a := epoch_le e
    have b := slot_order e
    have z := ((h.lower (36*level n+60)).repeat 11).shift (epoch n-epoch i)
    rw [Nat.one_mul,show (19:Int)-↑(36*level n+60:Nat)=slot n-41 by unfold slot cursor;omega] at z
    intro k hk
    rw [interval,show epoch n+2^(36*level n+60)*11-epoch i=
      (epoch n-epoch i)+2^(36*level n+60)*11 by
        rw [Nat.add_comm (epoch n),Nat.add_sub_assoc a,Nat.add_comm],add,z _ (by omega)]
    exact ih k hk

theorem replay (h : Fixed x 19 1) (e : i≤m) (t : Nat) :
    ∀ k≥slot i-40,frame x (epoch m-epoch i+t) k=frame x t k := by
  intro k hk
  rw [Nat.add_comm,add]
  exact reset (h.shift _) e _ (by omega)

end Rule30.Quad.Duplex
