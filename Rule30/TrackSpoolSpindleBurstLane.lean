import Rule30.TrackSpoolSpindleBurstCause

/-!
One lane first thins with its ordinary keep or drop schedule,
then uses its own generated letter to run the entire high-phase
serialization. No part of either stock depends on that letter.
-/
namespace Rule30.TrackSpool.Spindle.Burst
open HiddenTile.Ivy.Fifo (Word)
open StripPlan (Part)
open Pass (Letter Record select schedule mode now after)
open Ruler (frame)
set_option maxHeartbeats 4000000

def low (m : Pass.Mode) : Part :=
  ⟨24,14,Pass.stock m,by decide,(Pass.table m).1⟩
def odd (i k : Nat) := decide (i/2^k%2=1)
def codes (P : Word) (i k n : Nat) :=
  (schedule i k n).map low++program (decide (2^(k+n)∣i)) (odd i (k+n)) P

def Lane (x : Row) (j : Int) (P : Word) (i k n : Nat) (b : Bool) :=
  Letter x j (select i k b) ∧ StripPlan.Ready x j (codes P i k n)

theorem size (P : Word) (i k n : Nat) :
    StripPlan.width (codes P i k n)=24*n+39*(P.length+1) := by
  have w (s : List Pass.Mode) :
      StripPlan.width (s.map low)=24*s.length := by
    induction s with
    | nil => rfl
    | cons m ms ih =>
      rw [List.map_cons,StripPlan.width,ih,List.length_cons,show (low m).width=24 by rfl]
      omega
  rw [codes,StripPlan.width_append,w,Pass.size,length]

theorem tail (P : Word) (i k n : Nat) :
    codes P i k (n+1)=low (mode i k)::codes P i (k+1) n := by
  rw [codes,codes,schedule,List.map_cons,List.cons_append,
    show k+(n+1)=k+1+n by omega]

variable {x : Row} {j : Int} {i n k : Nat} {b : Bool} {P : Word}

theorem Lane.step (h : Lane x j P i k (n+1) b) :
    Record (frame x 7) (j-14) (select i k b) ∧
      Lane (frame x 14) (j-24) P i (k+1) n b := by
  obtain ⟨a,s⟩ := h
  rw [tail] at s
  have p := s.again (by
    intro u l
    change u+24<2*14 at l
    exact a.clear u (by omega))
  rw [←Pass.beforeSlot] at a
  have z := Pass.action a s.first
  rw [Pass.beforeSlot,Pass.afterSlot] at z
  exact ⟨z.1,z.2,p⟩

theorem Lane.run (h : Lane x j P i 0 n b) (l : k≤n) :
    Lane (frame x (14*k)) (axis j k) P i k (n-k) b := by
  induction k with
  | zero => simpa [axis,Ruler.origin] using h
  | succ k ih =>
    have s := ih (by omega)
    rw [show n-k=n-(k+1)+1 by omega] at s
    rw [Nat.mul_succ,Ruler.add,show axis j (k+1)=axis j k-24 by unfold axis;omega]
    exact s.step.2

theorem Lane.lowY (h : Lane x j P i 0 n b) (l : k<n) :
    Record (frame x (14*k+7)) (axis j k-14) (select i k b) := by
  have p := h.run (Nat.le_of_lt l)
  rw [show n-k=n-(k+1)+1 by omega] at p
  rw [Ruler.add]
  exact p.step.1

theorem Lane.start (h : Lane x j P i 0 n b) :
    Letter (frame x (14*n)) (axis j n) (select i n b) ∧
    StripPlan.Ready (frame x (14*n)) (axis j n)
      (program (select i n b).isSome (odd i n) P) := by
  have a := h.run (Nat.le_refl n)
  rw [Nat.sub_self,Lane,codes,Nat.add_zero,schedule,List.map_nil,List.nil_append] at a
  rw [show (select i n b).isSome=decide (2^n∣i) by
    by_cases g : 2^n∣i <;> simp [select,g]]
  exact a

theorem Lane.high (h : Lane x j P i 0 n b) :
    Ytape (frame x (14*n)) (axis j n) P.length=Pass.printed (capture P) (select i n b) ∧
    Ztape (frame x (14*n)) (axis j n) P.length=
      Pass.printed (result P) (accept (select i n b) (odd i n)) :=
  Burst.high h.start.1 h.start.2

theorem Lane.feedback (h : Lane x j P i 0 n b) (l : 2^n∣i) (d : Bool) :
    let y := frame x (14*n)
    let k := axis j n
    let z := First y k d
    frame y 1 (k+4)=b ∧ z (k+4)=d ∧ (∀r,r≠k+4 → z r=frame y 1 r) ∧
    trialY z k P.length=capture P d ∧
    trialZ z k P.length=(if odd i n then result P d else []) := by
  have g := h.start
  rw [select,if_pos l] at g
  exact Burst.feedback g.1 g.2 d

end Rule30.TrackSpool.Spindle.Burst
