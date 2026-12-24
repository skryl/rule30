import Rule30.Period20MemoryReturn

/-! A moving word that occurs exactly once per enabled visit. The single-pass check uses only the two literal lengths and the four possible combinations of length and trigger. -/
namespace Rule30.Period20.Memory
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

def markWidth (long : Bool) := if long then 11 else 7
def pattern (long : Bool) := if long then 659 else 121
def marked (long : Bool) (x : Row) := Block.atSite ⟨markWidth long,pattern long⟩ x 21
def stamp (long : Bool) := 15*long.toNat+5
def matchesWord (long : Bool) (w : Nat) : Prop :=
  (w >>> 3)%2^markWidth long=pattern long

def checked (long go : Bool) : Nat → Nat × Bool
  | 0 => (loadedWord long false go false,true)
  | t+1 =>
    let p := checked long go t
    let n := width long.toNat
    (nextWord (extend n t p.1)%2^n, p.2 &&
      (decide ((p.1 >>> 3)%2^markWidth long=pattern long) == (go && decide (t=stamp long))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 64000000 in
theorem scan : ∀long go : Bool,(checked long go (spacing long)).2=true := by decide +kernel

variable (long go : Bool) (t : Nat)

theorem state :
    (checked long go t).1=sweep (width long.toNat) (loadedWord long false go false) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [checked,ih,sweep]

theorem certified (n : Nat) (p : (checked long go n).2=true) (h : t<n) :
    matchesWord long (checked long go t).1 ↔ go=true ∧ t=stamp long := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [checked] at p
    dsimp only at p
    rw [Bool.and_eq_true,beq_iff_eq] at p
    by_cases e : t=n
    · subst t
      have eq := congrArg (fun c : Bool => c=true) p.2
      simp only [decide_eq_true_eq,Bool.and_eq_true] at eq
      exact Iff.of_eq eq
    exact ih p.1 (by omega)

theorem markBits : 3+markWidth long≤width long.toNat ∧ pattern long<2^markWidth long := by
  cases long <;> decide

theorem markTest {x : Row} {w : Nat} (h : Fits x long.toNat w) :
    marked long x ↔ matchesWord long w := by
  have u := (markBits long).1
  have q := Block.read h (a:=3) (w:=markWidth long) u
  change Block.atSite ⟨markWidth long,(w >>> 3)%2^markWidth long⟩ x 21 at q
  constructor
  · intro e
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases a : i<markWidth long
    · exact (q i a).symm.trans (e i a)
    rw [Nat.testBit_mod_two_pow,decide_eq_false a,Bool.false_and]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (markBits long).2
      (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  intro e
  rw [marked,←show (w >>> 3)%2^markWidth long=pattern long from e]
  exact q

theorem scanned (h : t<spacing long) :
    marked long (frame (literal (fun _ => false) false go long.toNat) t) ↔
      go=true ∧ t=stamp long := by
  have a := loaded (fun _ => false) false go long.toNat
  have q := a.sweep a.pack t
  rw [show literal (fun _ => false) false go long.toNat 18=false from rfl] at q
  rw [markTest long q,←state]
  exact certified long go t _ (scan long go) h

end Rule30.Period20.Memory
