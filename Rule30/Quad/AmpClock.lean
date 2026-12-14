import Rule30.Quad.AmpCompiler

/-!
The launch positions descend by fourteen rays each. A sparse sequence
of launch times makes all earlier selected records recur together.
The bound uses only the fixed strict upper tail. It applies to
arbitrary data and remains valid after finite changes below the tail.
-/
namespace Rule30.Quad.Amp
open Ruler Packet Plan.Packed
open Wave (Fixed)

def level : Nat → Nat
  | 0 => 0
  | n+1 => level n + 2^(14*level n+13)

def epoch (n : Nat) := 8*level n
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

theorem epoch_gap (e : i<n) : epoch i+8≤epoch n := by
  have z := level_lt e
  unfold epoch;omega

theorem slot_order (e : i≤n) : slot n≤slot i := by
  have z := level_le e
  unfold slot cursor;omega

theorem slot_gap (e : i<n) : slot n+14≤slot i := by
  have z := level_lt e
  unfold slot cursor;omega

theorem slot_le (n : Nat) : slot n≤0 := by unfold slot cursor;omega

theorem interval (n : Nat) : epoch (n+1)=epoch n+2^(14*level n+16) := by
  unfold epoch
  rw [level,Nat.mul_add,show 14*level n+16=3+(14*level n+13) by omega,
    Nat.pow_add 2 3,show (2:Nat)^3=8 by decide]

theorem reset (h : Fixed x (-8) 32) (e : i≤m) :
    Fixed x (slot i-19) (epoch m-epoch i) := by
  induction e with
  | refl =>
    intro k _
    rw [Nat.sub_self,origin]
  | @step n e ih =>
    have a := epoch_le e
    have b := slot_order e
    have z := (h.lower (14*level n+11)).shift (epoch n-epoch i)
    rw [show (-8:Int)-↑(14*level n+11:Nat)=slot n-19 by unfold slot cursor;omega,
      show (32:Nat)*2^(14*level n+11)=2^(14*level n+16) by
        rw [show (32:Nat)=2^5 by decide,←Nat.pow_add,
          show 5+(14*level n+11)=14*level n+16 by omega]] at z
    intro k hk
    rw [interval,show epoch n+2^(14*level n+16)-epoch i=
      (epoch n-epoch i)+2^(14*level n+16) by
        rw [Nat.add_comm (epoch n),Nat.add_sub_assoc a,Nat.add_comm],add,z _ (by omega)]
    exact ih k hk

theorem replay (h : Fixed x (-8) 32) (e : i≤m) (t : Nat) :
    ∀ k≥slot i-18,frame x (epoch m-epoch i+t) k=frame x t k := by
  intro k hk
  rw [Nat.add_comm,add]
  exact reset (h.shift _) e _ (by omega)

def Cap (x : Row) := x 1=true ∧ ∀ i>1,x i=false

theorem cap (q : Bool) (w : List Op) : Cap (initial q w) :=
  ⟨(start q w).port.bits.2,fixed_right q w⟩

theorem Cap.shift (h : Cap x) (t : Nat) : Cap (frame x t) := by
  have a : ∀ i≥1, frame x t i=x i := by
    induction t with
    | zero => rw [origin];exact fun _ _ => rfl
    | succ t ih =>
      intro i hi
      rw [add,Glider.Courier.tick,ih _ hi,ih _ (by omega),ih _ (by omega),
        h.2 (i+1) (by omega),h.2 (i+2) (by omega)]
      simp [localRule]
  exact ⟨(a _ (by decide)).trans h.1,fun i hi => (a _ (by omega)).trans (h.2 _ hi)⟩

set_option maxHeartbeats 2000000 in
private theorem bound (a : Fin 256) :
    agree 9 (evolve (join 1 8 a.val 1) 32) (join 1 8 a.val 1)=true := by
  decide +revert +kernel

theorem Cap.fixed (h : Cap x) : Fixed x (-8) 32 := by
  let d (i : Nat) := x (-7+↑i)
  have b : Has x (-7) 8 (pack d 8) := by
    intro i hi
    simp [pack_bit,d,hi]
  have c : Has x (-7+↑(8:Nat)) 65 1 := by
    intro i hi
    cases i with
    | zero => exact h.1.symm
    | succ i =>
      rw [h.2 _ (by omega),show (1:Nat)=2^0 by decide,Nat.testBit_two_pow]
      simp
  have z := b.append c
  have p := (Glider.after z 32 (m:=9) (by decide)).replace (Nat.le_refl _)
    (bound ⟨pack d 8,pack_lt _ 8⟩)
  intro k hk
  by_cases a : 1<k
  · rw [(h.shift 32).2 _ a,h.2 _ a]
  have e := (p (k+7).toNat (by omega)).symm.trans (z _ (by omega))
  rwa [show -7+↑(k+7).toNat=k by omega] at e

end Rule30.Quad.Amp
