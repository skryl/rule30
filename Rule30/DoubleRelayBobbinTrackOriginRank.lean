import Rule30.DoubleRelayBobbinTrackOriginTrace

/-! The elapsed strobe count itself determines the opening ordinal and the consumed prefix of the initial tape. The current tape and its length are not supplied to either decoding function. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Origin
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Center (Edge)
set_option Elab.async false

/-- At every opening all lower base-eight digits are odd, and the
digit at the current command is even. -/
def index (h : Nat) : Nat :=
  if e : h%2=0 then 0 else index (h/8)+1
termination_by h
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

/-- Before the even digit, 3 is an original low, 1 an original high
and 7 an already exhausted original tape. -/
def prior (h : Nat) : Word :=
  if e : h%2=0 ∨ h%8=7 then [] else decide (h%8=1)::prior (h/8)
termination_by h
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def Balance (w v : Word) (n h : Nat) :=
  h+(Queue.body w+1)=8^n*(Queue.body v+1)

variable {w v : Word} {n h : Nat}

theorem Balance.zero (e : Balance w v 0 h) : h%2=0 := by
  rw [Balance,Nat.pow_zero,Nat.one_mul] at e
  have a := Queue.twice w
  have b := Queue.twice v
  omega

theorem Balance.next (e : Balance w v (n+1) h) :
    h%2=1 ∧ Balance w.tail v n (h/8) ∧
    h%8=(match w with | [] => 7 | b::_ => if b then 1 else 3) := by
  rw [Balance,Nat.pow_succ',Nat.mul_assoc] at e
  cases w with
  | nil =>
    rw [Queue.body] at e
    change h%2=1 ∧ h/8+(0+1)=8^n*(Queue.body v+1) ∧ h%8=7
    omega
  | cons b w =>
    rw [Queue.body] at e
    cases b <;> simp [Balance,Bool.toNat] at e ⊢ <;> omega

theorem Balance.read (e : Balance w v n h) : index h=n ∧ prior h=w.take n := by
  induction n generalizing w h with
  | zero =>
    rw [index,dif_pos e.zero,prior,dif_pos (.inl e.zero),List.take_zero]
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨u,z,l⟩ := e.next
    obtain ⟨d,f⟩ := ih z
    rw [index,dif_neg (by omega),d,prior]
    cases w with
    | nil =>
      change h%8=7 at l
      rw [dif_pos (.inr l),List.take_nil]
      exact ⟨rfl,rfl⟩
    | cons b w =>
      rw [List.tail_cons] at f
      cases b
      · change h%8=3 at l
        rw [dif_neg (by omega),decide_eq_false (by omega),f,List.take_succ_cons]
        exact ⟨rfl,rfl⟩
      change h%8=1 at l
      rw [dif_neg (by omega),decide_eq_true l,f,List.take_succ_cons]
      exact ⟨rfl,rfl⟩

theorem Balance.full (e : Balance w v n h) (u : w.length≤n) :
    index h=n ∧ prior h=w := by
  rw [e.read.1,e.read.2,List.take_of_length_le u]
  exact ⟨rfl,rfl⟩

end Rule30.DoubleRelay.Bobbin.Track.Origin
