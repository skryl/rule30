import Rule30.QueueDialFreshMeter

/-! One finite pulse counter at each comparison side records enough to read the head at entry and to distinguish exhaustion. The state set is 0 through 12. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fresh
open Pulse (Word)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
local notation "meter" => Portico.unit
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 800000

namespace Entry
variable (p : CTS.Program) (w : Word)

def pack (t : Nat) := if t≤4 then t else 5+(t-5)%8
def next (a : Nat) := if a=12 then 5 else a+1

theorem progress (t : Nat) : next (pack t)=pack (t+1) := by
  unfold next pack;repeat' first | split | omega

def digit (m : Nat) : Nat → Nat
  | 0 => 0
  | s+1 => if Wake.seedTime p w≤s+1 ∧ Wake.carry p w (s+1) (m+1)=true
           then next (digit m s) else digit m s

theorem finite (m s : Nat) : digit p w m s≤12 := by
  induction s with
  | zero => rw [digit];omega
  | succ s ih => rw [digit];unfold next;repeat' first | split | omega

theorem display (j m : Nat) (l : Bearing.level p w≤j)
    (a : -↑(m+1:Nat)=(meter p w).tap j) (s : Nat) :
    digit p w m s=pack (s/2^(j+1)) := by
  have b : Wake.seedTime p w≤2^(j+1) := by
    rw [Wake.seedTime,Gauge.scale,Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) l)
  induction s with
  | zero => simp [digit,pack]
  | succ s ih =>
    have f (u : Wake.seedTime p w≤s+1) := Wake.atTap p w (s+1) _ _
      (Nat.le_trans (Wake.fits p w) u) a
    have g : (Wake.seedTime p w≤s+1 ∧ Wake.carry p w (s+1) (m+1)=true)
        ↔ 2^(j+1) ∣ s+1 := by
      constructor
      · exact fun y => (f y.1).mp y.2
      intro h
      have u := Nat.le_trans b (Nat.le_of_dvd (by omega) h)
      exact ⟨u,(f u).mpr h⟩
    rw [digit,Nat.succ_div,ih]
    simp only [g,progress]
    split <;> rfl

/-- A low head has a different return rank from a high head. -/
def factor : Option Bool → Nat
  | some false => 4
  | _ => 1

def decode (old : Option Bool) (a : Nat) : Option Bool :=
  if a=factor old then none
  else some (if factor old=1 then decide (a%8=4) else decide (a%8=0))

theorem logic (old : Option Bool) (v : Word) :
    decode old (pack (factor old*(body v/2+1)))=v.head? := by
  cases v with
  | nil =>
    cases old with
    | none => rfl
    | some b => cases b <;> rfl
  | cons b v =>
    have ev := twice v
    have k : factor old=1 ∨ factor old=4 := by
      cases old with
      | none => exact .inl rfl
      | some c => cases c <;> decide
    rw [decode,body,List.head?_cons]
    rcases k with k|k <;> rw [k] <;> cases b <;>
      simp [pack] <;> (repeat' first | split | omega | (simp;omega))

end Entry

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fresh
