import Rule30.QueueDialKiteMark

/-! Send the incoming count modulo three at the first discrepancy.
The count is taken before the discrepancy updates its own latch. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Kite
open Pulse (Word)
open Ruler (frame)
local notation "line" => Beacon.code.row
set_option Elab.async false
set_option maxRecDepth 4800
set_option maxHeartbeats 650000

def color (x : Row) (s : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => if past x s m then (color x s m+1)%3 else color x s m

def wire (x : Row) (s : Nat) : Nat → Option Nat
  | 0 => none
  | m+1 => if flash x s m then some (color x s m) else wire x s m

theorem finite (x : Row) (s m : Nat) : color x s m<3 := by
  induction m with
  | zero => rw [color];decide
  | succ m ih => rw [color];split <;> omega

theorem quiet (x : Row) (s a b : Nat) (l : a≤b)
    (g : ∀m,a≤m → m<b → past x s m≠true) : color x s b=color x s a := by
  induction b with
  | zero => rw [show a=0 by omega]
  | succ b ih =>
    by_cases e : a=b+1
    · rw [e]
    rw [color,if_neg (g _ (by omega) (by omega))]
    exact ih (by omega) (fun m y z => g m y (by omega))

variable (w : Word)

theorem numbered (s k : Nat)
    (g : ∀i<k,past (line w) s (lead w s+depth i)=true) :
    color (line w) s (lead w s+depth k)=k%3 := by
  induction k with
  | zero =>
    have e : color (line w) s (lead w s+depth 0)=color (line w) s 0 := by
      apply quiet _ _ _ _ (Nat.zero_le _)
      intro m _ k h
      obtain ⟨j,f⟩ := positions w s m h
      cases j with
      | zero => omega
      | succ j =>
        have := ordered (show 0<j+1 by omega)
        omega
    rw [e];rfl
  | succ k ih =>
    have y := ordered (show k<k+1 by omega)
    have e : color (line w) s (lead w s+depth (k+1))=
        color (line w) s (lead w s+depth k+1) := by
      apply quiet _ _ _ _ (by omega)
      intro m a b h
      obtain ⟨j,f⟩ := positions w s m h
      rcases Nat.lt_trichotomy j k with l|l|l
      · have := ordered l;omega
      · subst j;omega
      by_cases u : j=k+1
      · subst j;omega
      have := ordered (show k+1<j by omega);omega
    rw [e,color,if_pos (g _ (by omega)),ih (fun i l => g i (by omega))]
    omega

theorem received (s k d m : Nat) (g : age w s=2^k*(2*d+1))
    (h : ∀i<k,2^i≤s) (l : lead w s+depth k<m) :
    wire (line w) s m=some (k%3) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [wire]
    by_cases a : m=lead w s+depth k
    · subst m
      rw [if_pos ((emits w s k d g _).mpr rfl),numbered w s k (fun i u =>
        lit w s k d g i u (h i u))]
    rw [if_neg (fun y => a ((emits w s k d g m).mp y))]
    exact ih (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Kite
