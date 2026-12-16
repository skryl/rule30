import Rule30.TrackChimeConeLoss

/-! Compare the first loss of two oscillators. A high lies exactly
on the partner's light ray. A low is inside. Exhaustion is outside. -/
namespace Rule30.TrackChime.Cone
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue
set_option Elab.async false
set_option maxHeartbeats 1300000

def digit (u : Word) := body u/2+72
def lead : Option Bool → Nat
  | some true => 0
  | some false => 1
  | none => 3

def trail : Option Bool → Nat
  | some true => 0
  | some false => 2
  | none => 1

def classify (a b : Nat) : Option Bool := if b<a then none else some (decide (a=b))

theorem firstDigit (u : Word) (r : Nat) :
    lead u.head?≤3 ∧ (digit u+80*r)%2^(lead u.head?+1)=2^lead u.head? := by
  cases u with
  | nil =>
    change 3≤3 ∧ (72+80*r)%16=8
    omega
  | cons b v =>
    cases b <;> simp [lead,digit,body,Bool.toNat] <;> omega

theorem secondDigit (u : Word) (r : Nat) :
    trail u.head?≤3 ∧ (digit u+80*r+18)%2^(trail u.head?+1)=2^trail u.head? := by
  cases u with
  | nil =>
    change 1≤3 ∧ (72+80*r+18)%4=2
    omega
  | cons b v =>
    have := twice v
    cases b <;> simp [trail,digit,body,Bool.toNat] <;> omega

variable (p : CTS.Program) (w : Word) (i : Nat)

theorem compare (u : Option Bool) :
    classify (lag p w i (lead u)) (lag p w i (trail u))=u := by
  cases u with
  | none =>
    have := growing p w i (show 1<3 by decide)
    simp [classify,lead,trail,this]
  | some b =>
    have := growing p w i (show 1<2 by decide)
    cases b
    · rw [classify,lead,trail,if_neg (by omega),decide_eq_false (by omega)]
    simp [classify,lead,trail]

def epoch (n q r : Nat) := n+80*r*q
def partner (n q s : Nat) := epoch n q s+18*q
def inspect (x : Row) (a b q : Nat) := classify (wait x a q) (wait x b q)

theorem truth (u : Word) (r s : Nat) :
    LossTime (row p w) (epoch (half p w i*digit u) (half p w i) r) (half p w i)
      (lag p w i (lead u.head?)) ∧
    LossTime (row p w) (partner (half p w i*digit u) (half p w i) s) (half p w i)
      (lag p w i (trail u.head?)) := by
  have a := firstDigit u r
  have b := secondDigit u s
  rw [partner,epoch,epoch,Nat.mul_comm (80*r),Nat.mul_comm (80*s),Nat.mul_comm 18,
    ←Nat.mul_add,←Nat.mul_add,←Nat.mul_add]
  exact ⟨exactAge p w i _ _ a.1 a.2,exactAge p w i _ _ b.1 b.2⟩

theorem reads (u : Word) (r s : Nat) :
    inspect (row p w)
      (epoch (half p w i*digit u) (half p w i) r)
      (partner (half p w i*digit u) (half p w i) s) (half p w i)=u.head? := by
  obtain ⟨a,b⟩ := truth p w i u r s
  rw [inspect,a.reading,b.reading,compare]

end Rule30.TrackChime.Cone
