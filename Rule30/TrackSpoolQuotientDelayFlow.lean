import Rule30.TrackSpoolQuotientDelayDigits
import Rule30.Accumulator

/-!
The entire tape west of an effective port evolves under a common
unitriangular map for each complete 3060-tick interval. The usual
observation at pulse arrival may be arbitrarily late.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Time
open HiddenTile HiddenFollow.Phase Arithmetic
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000

def input (t : Nat) : Arithmetic.Signal :=
  let v := pair (24+t)
  (v.testBit 0,v.testBit 1)

def flow : Nat → Transform
  | 0 => id
  | t+1 => fun u => act (input t) (flow t u)

def west (x : Row) (j : Int) : Arithmetic.Tape := fun i => x (j-1-↑i)

theorem law (t : Nat) : Unitriangular (flow t) := by
  induction t with
  | zero => exact fun _ _ _ _ => rfl
  | succ t ih => exact ih.comp (control _)

theorem roll (n a : Nat) (u : Arithmetic.Tape) :
    flow (3060*n+a) u=flow a (flow (3060*n) u) := by
  induction a with
  | zero => rfl
  | succ t ih =>
    have f : input (3060*n+t)=input t := by
      simp only [input,pair,show (24+(3060*n+t))%34=(24+t)%34 by omega]
    rw [←Nat.add_assoc]
    simp only [flow,ih,f]

variable {x : Row} {j : Int} {t : Nat}

theorem inputs (h : Border x j (24+t)) :
    (input t).1=x j ∧ ((input t).1 || (input t).2)=(x j || x (j+1)) := by
  obtain ⟨q,s,a⟩ := h.small
  have u := s 0 (by decide)
  have v := s 1 (by decide)
  simp only [Int.natCast_zero,Int.add_zero,Int.natCast_one] at u v
  simp only [input,←a,u,v]
  exact (by decide : ∀q : Fin 4, (eff q.val).testBit 0=q.val.testBit 0 ∧
    ((eff q.val).testBit 0 || (eff q.val).testBit 1)=(q.val.testBit 0 || q.val.testBit 1)) q

theorem advance (h : Border (frame x t) j (24+t)) :
    west (frame x (t+1)) j=act (input t) (west (frame x t) j) := by
  funext i
  obtain ⟨r,s⟩ := inputs h
  rw [west,HiddenTile.advance,localRule,act]
  congr 1
  match i with
  | 0 =>
    rw [drive,s]
    congr 2 <;> omega
  | 1 =>
    rw [drive,r,west]
    congr 2 <;> omega
  | i+2 =>
    rw [drive,west,west]
    congr 2 <;> omega

theorem physical (h : ∀r<t,Border (frame x r) j (24+r)) :
    west (frame x t) j=flow t (west x j) := by
  induction t with
  | zero => rw [Ruler.origin];rfl
  | succ t ih =>
    rw [advance (h t (Nat.lt_succ_self _)),ih (fun _ l => h _ (by omega)),flow]

theorem forward {u : Arithmetic.Tape} {k : Nat} (h : Accumulator.Front u k)
    (t : Nat) : Accumulator.Front (flow t u) (k+2*t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [flow,show k+2*(t+1)=k+2*t+2 by omega]
    exact ih.next _

end Rule30.TrackSpool.Quotient.Delay.Time
