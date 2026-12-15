import Rule30.MovingLinkLock
import Rule30.WatchHeadCanalDiagonalScan

/-! No word on d−3 through d+9 of a locked station appears anywhere
in the undisturbed Canal medium. The phase and station numbering
of the proposed replacement may be chosen after seeing the row. -/
namespace Rule30.MovingLink
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Frontier.Diagonal (bit bits spin spinAt)

set_option exponentiation.threshold 1024

/-- An arbitrary spatial window of the Canal pattern. -/
def Match (x : Row) (b : Int) (k : Nat) :=
  ∃ a : Int, ∀ i : Nat, i < k → x (b+↑i) = bit (a+↑i)

private def sample (t z j : Nat) : Bool :=
  if j<4 then ground t (3-j) else z.testBit (j-4)

/-- Bit j means that the current prefix has survived at offset j. -/
private def starts (t z : Nat) : Nat → Nat
  | 0 => 2^533-1
  | n+1 => starts t z n &&&
      if sample t z n then spin bits n else spin bits n ^^^ (2^533-1)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem noneLeft : ∀ p : Fin 13, ∀ z ∈ safe p.val,
    starts p.val z 13=0 := by decide +kernel

private theorem compatible (a : Int) (t z n : Nat) (l : n≤13)
    (h : ∀ i : Nat, i<n → sample t z i=bit (a+↑i)) :
    (starts t z n).testBit (a%533).toNat=true := by
  have r : (a%533).toNat<533 := by omega
  induction n with
  | zero =>
    rw [starts,Nat.testBit_two_pow_sub_one,decide_eq_true r]
  | succ n ih =>
    have f : (spin bits n).testBit (a%533).toNat=sample t z n := by
      rw [spinAt (by decide +kernel) r (by omega),h n (by omega),bit,
        show ((a%533).toNat+n)%533=((a+↑n)%533).toNat by omega]
    rw [starts,Nat.testBit_and,ih (by omega) (fun _ v => h _ (by omega)), Bool.true_and]
    cases e : sample t z n
    · rw [if_neg (by decide),Nat.testBit_xor,f,e,Nat.testBit_two_pow_sub_one,decide_eq_true r];rfl
    · rw [if_pos rfl,f,e]

theorem thirteen {x : Row} {d : Int} {t : Nat} (h : Locked x d t) :
    ¬Match x (d-3) 13 := by
  obtain ⟨l,z,u,v⟩ := h
  rintro ⟨a,e⟩
  have f : ∀ i : Nat, i<13 → sample (t%13) z i=bit (a+↑i) := by
    intro i k
    rw [←e i k,sample]
    split
    · rw [show d-3+↑i=d-↑(3-i:Nat) by omega,l]
      simp only [ground,field,Nat.mod_mod]
    · rw [show d-3+↑i=d+1+↑(i-4:Nat) by omega,←v _ (by omega)]
  have b := compatible a _ _ 13 (by decide) f
  rw [noneLeft ⟨t%13,by omega⟩ z u] at b
  simp at b

theorem forbidden {y : Nat → Row} {d : Int} {t : Nat} (h : Locked (y 0) d t)
    (f : Driven y d) (n : Nat) : ¬Match (y n) (d-3) 13 :=
  thirteen (preserved h f n)

end Rule30.MovingLink
