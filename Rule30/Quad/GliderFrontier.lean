import Rule30.Quad.GliderLanes

/-!
A bit-parallel checker for correlated right continuations of any
finite width. A bit in the mask records one possible continuation.
The image calculation is used backwards to check every allowed
input against a proposed output set. Promoted cells must agree
throughout the output set. The vacant places may then contain
arbitrary data.
-/
namespace Rule30.Quad.Glider.Frontier
open Ruler Packet Plan.Packed
open Center.Masks
open Center.Reverse (word short)
open Center (word_bit)

def choose (d s : Nat) (v : Bool) := compact d (s >>> v.toNat) d

variable {d s n m a b t c v u : Nat} {x : Row} {j : Int}

theorem choose_bit (s : Nat) (b : Bool) (small : u<2^d) :
    (choose d s b).testBit u=s.testBit (b.toNat+2*u) := by
  rw [choose,compact_even _ small,Nat.testBit_shiftRight]

def permit (d s : Nat) (b c : Bool) :=
  choose d (choose (d+1) (image d s) b) c

private theorem shift (x : Row) (j : Int) (d : Nat) :
    word (frame x 1) j d=word (step x) (j+1) d := by
  induction d generalizing j with
  | zero => rfl
  | succ d ih =>
    rw [word,word,ih]
    rfl

theorem permit_bit (x : Row) (j : Int) (d s : Nat) :
    (permit d s (x j) (x (j+1))).testBit (word x (j+2) d)=
      s.testBit (word (frame x 1) j d) := by
  rw [permit,choose_bit _ _ (short ..),show j+2=j+1+1 by omega,←word,
    choose_bit _ _ (short ..),image_bit _ _ (short ..),shift,word_next]

/-- At each promotion only the indicated head bit is allowed. -/
def trim (d v s : Nat) : Nat → Bool × Nat
  | 0 => (true,s)
  | k+1 =>
    let b := v.testBit 0
    let rest := trim (d-1) (v >>> 1) (choose (d-1) s b) k
    (((choose (d-1) s (!b) &&& full (d-1)) == 0) && rest.1,rest.2)

theorem trimmed (active : s.testBit (word x j d)=true) (fits : c≤d)
    (ok : (trim d v s c).1=true) :
    Has x j c v ∧ (trim d v s c).2.testBit (word x (j+c) (d-c))=true := by
  induction c generalizing d v s j with
  | zero =>
    simp only [trim,Nat.sub_zero,Int.natCast_zero,Int.add_zero]
    exact ⟨fun _ hi => by omega,active⟩
  | succ c ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [trim] at ok
      simp only [Nat.add_sub_cancel,Bool.and_eq_true,beq_iff_eq] at ok
      have head : (choose d s (x j)).testBit (word x (j+1) d)=true := by
        rw [choose_bit _ _ (short ..),←word]
        exact active
      have hit : v.testBit 0=x j := by
        by_cases h : v.testBit 0=x j
        · exact h
        have bad : (!v.testBit 0)=x j := by
          exact (show ∀ a b : Bool,a≠b → (!a)=b by decide) _ _ h
        have z := congrArg (fun w => Nat.testBit w (word x (j+1) d)) ok.1
        simp only [bad,Nat.testBit_and,head,full_bit,decide_eq_true (short ..)] at z
        simp at z
      rw [←hit] at head
      obtain ⟨h,q⟩ := ih head (by omega) ok.2
      constructor
      · intro i hi
        cases i with
        | zero => simpa only [Int.natCast_zero,Int.add_zero] using hit
        | succ i =>
          have z := h i (by omega)
          rw [Nat.testBit_shiftRight,show 1+i=i+1 by omega,
            show j+1+↑i=j+↑(i+1:Nat) by omega] at z
          exact z
      rw [trim]
      simpa only [Nat.add_sub_cancel,Nat.succ_sub_succ_eq_sub,
        show j+1+↑c=j+↑(c+1:Nat) by omega] using q

private theorem clip (x : Row) (j : Int) {r d : Nat} (h : r≤d) :
    word x j d%2^r=word x j r := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases k : i<r
  · rw [decide_eq_true k,Bool.true_and,word_bit _ _ (by omega),word_bit _ _ k]
  rw [decide_eq_false k,Bool.false_and]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short x j r)
    (Nat.pow_le_pow_right (by decide) (by omega)))).symm

def fill (d c s : Nat) := repeatBlock (2^(d-c)) s c

theorem filled (fits : c≤d) (active : s.testBit (word x j (d-c))=true) :
    (fill d c s).testBit (word x j d)=true := by
  rw [fill,repeat_bit,←Nat.pow_add,Nat.sub_add_cancel fits,decide_eq_true (short ..),
    Bool.true_and,clip _ _ (by omega)]
  exact active

end Rule30.Quad.Glider.Frontier
