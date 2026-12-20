import Rule30.BlankCodePairWord

/-!
An exact finite check starts the induction for two ultimately
periodic families of finite seeds. A seven-step light cone
can cross at most fourteen input sites before its right end.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

variable {S : Int → Prop} {r l : Int}

namespace PairWord

def prefix64 (z : Nat) : Nat := ((z <<< 2) ^^^ ((z <<< 1) ||| z)) % 2^64

theorem next64 (a : Edge x b) :
    word (step x) (b-1) 64 = prefix64 (word x b 64) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [prefix64,Nat.testBit_mod_two_pow]
  by_cases small : j<64
  · rw [decide_eq_true small,Bool.true_and,word_bit _ _ small,
      Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,
      word_bit _ _ small,word_bit _ _ (by omega),word_bit _ _ (by omega),step,localRule]
    rcases show j=0 ∨ j=1 ∨ 2≤j by omega with rfl|rfl|large
    · simp [a.2 (b-1) (by omega),a.2 (b-1-1) (by omega)]
    · simp [a.2 (b-1) (by omega)]
    · simp only [decide_eq_true large,decide_eq_true (show 1 ≤ j by omega),
        Bool.true_and,ge_iff_le]
      rw [show b-1+↑j-1=b+↑(j-2) by omega,show b-1+↑j=b+↑(j-1) by omega,
          show b+↑(j-1)+1=b+↑j by omega]
  · rw [← Nat.mod_eq_of_lt (short (step x) (b-1) 64),Nat.testBit_mod_two_pow]
    simp [small]

def lead64 (z : Nat) : Nat → Nat
  | 0 => z
  | k+1 => prefix64 (lead64 z k)

theorem start {w : Nat} (f : Whole x 0 c) (h : c+14<64) (a : 0≤i) (l : i+13≤64)
    (p : ∀j : Fin 64, (lead64 (word x 0 64) 7).testBit j.val=pattern w i j.val)
    (r : Int) : run x 7 (-7+r)=pattern w i r := by
  have path (k : Nat) : word (run x k) (0-↑k) 64 = lead64 (word x 0 64) k := by
    induction k with
    | zero => simp [lead64,run]
    | succ k ih =>
      rw [run,show (0:Int)-↑(k+1)=(0:Int)-↑k-1 by omega,next64 (f.first.after k),ih,lead64]
  by_cases neg : r<0
  · rw [(f.after 7).first.2 _ (by omega),pattern,tile,tile,if_neg (by omega),if_neg (by omega)]
    rfl
  by_cases high : 64≤r
  · rw [(f.after 7).ends _ (by omega),pattern,tile,tile,if_neg (by omega),if_neg (by omega)]
    rfl
  have b := p ⟨r.toNat,by omega⟩
  change (lead64 (word x 0 64) 7).testBit r.toNat=pattern w i r.toNat at b
  rw [←path,word_bit _ _ (by omega),Int.toNat_of_nonneg (by omega)] at b
  exact b

/-- Prepending one more period shifts the right cluster. On the
left the input agrees with the old one. On the right use the old
orbit translated by the exact length of the period. -/
theorem extend {w : Nat} {a : Int} (p : ∀r, run x 7 (-7+r)=pattern w i r)
    (far : 14+a≤i) (pos : 0<a)
    (left : ∀r, r<14+a → y r=x r)
    (right : ∀r, a≤r → y r=x (r-a)) (r : Int) :
    run y 7 (-7+r)=pattern w (i+a) r := by
  by_cases l : r<14+a
  · have eq : run y 7 (-7+r)=run x 7 (-7+r) :=
      light_cone fun j _ e => left _ (by omega)
    rw [eq,p,pattern,pattern]
    have zero (q : Int) (lt : q<0) : tile w q=false := if_neg (by omega)
    rw [zero (r-i) (by omega),zero (r-(i+a)) (by omega)]
  have eq : run y 7 (-7+r)=run (fun j => x (-a+j)) 7 (-7+r) :=
    light_cone fun j e _ => by rw [right _ (by omega),show j-a= -a+j by omega]
  rw [eq,shift,show -a+(-7+r)= -7+(r-a) by omega,p,pattern,pattern]
  have zero (q : Int) (lt : 13≤q) : tile w q=false := if_neg (by omega)
  rw [zero (r-a) (by omega),zero r (by omega),show r-a-i=r-(i+a) by omega]

end PairWord

end Rule30.BlankCode
