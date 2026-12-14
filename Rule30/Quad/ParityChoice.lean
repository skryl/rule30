import Rule30.Quad.ParityBranch

/-!
Finite certificates for ordinary single-site sensitivity. An accepted
prefix guarantees that toggling the indicated site reverses the read.
Both copies preserve the prescribed left half-line through the read.
-/
namespace Rule30.Quad.Parity.Choice
open Motion (Script Left)
open Center.Masks (full zeroes zeroes_bit)
open Center.Cycle (Member mask)
open Center.Reverse (short)
open Fresh (assign)

def toggle (x : Row) (j : Int) := assign x j (!x j)
def perm (n k a : Nat) :=
  ((a >>> 2^k) &&& zeroes n k) ||| ((a <<< 2^k) &&& (full n ^^^ zeroes n k))

variable {x : Row} {n k a : Nat} {t : Motion.Tape} {s : Script}

private theorem switched (x : Row) (j : Int) (lt : k<n) :
    Center.Reverse.word (toggle x (j+↑k)) j n =
      if x (j+↑k) then Center.Reverse.word x j n-2^k else Center.Reverse.word x j n+2^k := by
  induction n generalizing j k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero =>
      have eq : Center.Reverse.word (toggle x j) (j+1) n=Center.Reverse.word x (j+1) n := by
        apply Nat.eq_of_testBit_eq
        intro i
        by_cases e : i<n
        · rw [Center.word_bit _ _ e,Center.word_bit _ _ e,toggle,assign,if_neg (by omega)]
        have p := Nat.pow_le_pow_right (show 0<2 by decide) (show n≤i by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short _ _ _) p),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short _ _ _) p)]
      rw [Int.natCast_zero,Int.add_zero,Center.Reverse.word,eq,Center.Reverse.word]
      cases h : x j <;> simp [toggle,assign,h] <;> omega
    | succ k =>
      have p := ih (j+1) (k:=k) (by omega)
      have e : toggle x (j+↑(k+1:Nat)) j=x j := by
        rw [toggle,assign,if_neg (by omega)]
      rw [show j+1+↑k=j+↑(k+1:Nat) by omega] at p
      rw [Center.Reverse.word,e,p,Center.Reverse.word,Nat.pow_succ]
      cases h : x (j+↑(k+1:Nat))
      · simp;omega
      have lo : 2^k≤Center.Reverse.word x (j+1) n := by
        apply Nat.le_of_not_gt
        intro bad
        have m := Nat.testBit_lt_two_pow bad
        rw [Center.word_bit _ _ (show k<n by omega),
          show j+1+↑k=j+↑(k+1:Nat) by omega,h] at m
        contradiction
      simp;omega

theorem toggled (lt : k<n) (h : Member x 0 n (perm n k a)) :
    Member (toggle x (1+↑k)) 0 n a := by
  rw [Member,Int.zero_add,perm,Nat.testBit_or,Nat.testBit_and,Nat.testBit_and,
    Nat.testBit_shiftRight,Nat.testBit_shiftLeft,Nat.testBit_xor,
    Center.Masks.full_bit,decide_eq_true (short _ _ _),zeroes_bit lt (short _ _ _),
    Center.word_bit _ _ lt] at h
  rw [Member,Int.zero_add,switched _ _ lt]
  cases e : x (1+↑k) <;> simp [e,Nat.add_comm] at h ⊢
  · exact h
  exact h.2

def hits (n k : Nat) (s : Script) (b : Bool) :=
  Motion.scan n (mask n false b) s &&& perm n k (Motion.scan n (mask n false (!b)) s)
def both (n k : Nat) (s : Script) := hits n k s false ||| hits n k s true

theorem either {a b : Nat} (h : Member x 0 n (a ||| b)) :
    Member x 0 n a ∨ Member x 0 n b := by
  simpa only [Member,Nat.testBit_or,Bool.or_eq_true] using h

theorem result {b : Bool} (p : Left x 0 (Motion.code t s)) (lt : k<n)
    (h : Member x 0 n (hits n k s b)) :
    Left (run x s.length) 0 t ∧ run x s.length 1=b ∧
    Left (run (toggle x (1+↑k)) s.length) 0 t ∧
    run (toggle x (1+↑k)) s.length 1=(!b) := by
  have pos : 0<n := by omega
  have get {r : Row} {b : Bool} (e : Member r 0 n (mask n false b)) : r 1=b := by
    have bit : (Center.Reverse.word r (0+1) n).testBit 0=r 1 := by simpa using Center.word_bit r (0+1) pos
    cases b <;>
      simp only [Member,mask,Bool.false_eq_true,if_true,if_false,Center.Masks.full_bit,
        decide_eq_true (short _ _ _),zeroes_bit pos (short _ _ _),Nat.testBit_xor,bit] at e <;>
      simpa using e
  rw [Member,hits,Nat.testBit_and,Bool.and_eq_true] at h
  have p' : Left (toggle x (1+↑k)) 0 (Motion.code t s) := by
    intro i
    rw [toggle,assign,if_neg (by omega),p]
  have a := p.execute pos (w:=mask n false b) h.1
  have d := p'.execute pos (w:=mask n false (!b)) (toggled lt h.2)
  exact ⟨a.1,get a.2,d.1,get d.2⟩

theorem sound (p : Left x 0 (Motion.code t s)) (lt : k<n) (h : Member x 0 n (both n k s)) :
    Left (run x s.length) 0 t ∧ Left (run (toggle x (1+↑k)) s.length) 0 t ∧
    run (toggle x (1+↑k)) s.length 1=(!(run x s.length 1)) := by
  rcases either h with z|z <;> obtain ⟨a,b,c,d⟩ := result p lt z <;>
    exact ⟨a,c,by rw [d,b]⟩

end Rule30.Quad.Parity.Choice
