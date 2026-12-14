import Rule30.QuickRemote
import Rule30.QuickRelayLayout

/-!
The high payload, program and data leave every site through 32
unchanged across all comparisons for a common 134-tick interval.
There are no intermediate writes on the ordinary computation.
-/
namespace Rule30.Quick.Dispatch.Feed.Relay.Remote
open Return (Safe start half)

def input (m u v : Bool) (tail : Nat) := start (panel m u v ||| (tail <<< 725))

theorem loaded (m u v : Bool) (tail : Nat) : Loaded (input m u v tail) m u v :=
  withTail _ _ _

private theorem place (i : Nat) (u : Bool) :
    (u.toNat <<< 155).testBit i=(decide (i=155) && u) := by
  cases u
  · simp
  rw [Bool.toNat_true,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
  simp [eq_comm]

theorem layout (m u v : Bool) (tail : Nat) (i : Int) :
    input m u v tail i=if i=2 then v else if i=156 then u else input m false false tail i := by
  rw [input,input,start,start,state,state]
  by_cases e : i=2
  · subst i
    rw [if_pos rfl,if_neg (by decide),Nat.testBit_or,panel,Nat.testBit_or,Nat.testBit_or,
      seed,set_bit,if_pos (by decide),place,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
    simp
  rw [if_neg e]
  by_cases f : i=156
  · subst i
    have zero : ∀ m : Bool, (seed false ||| ((if m then 1874 else 0) <<< 112)).testBit 155=false :=
      by decide
    rw [if_pos rfl,if_neg (by decide),Nat.testBit_or,panel,Nat.testBit_or,place,
      Nat.testBit_shiftLeft,Nat.testBit_or,seed,set_bit,if_neg (by decide)]
    have q := zero m
    rw [Nat.testBit_or,seed,set_bit,if_neg (by decide)] at q
    rw [show ((156:Int)-1).toNat=155 by decide]
    rw [q]
    simp
  rw [if_neg f]
  split
  · rfl
  have a : (i-1).toNat≠1 := by omega
  have b : (i-1).toNat≠155 := by omega
  simp only [panel,Nat.testBit_or,seed,set_bit,if_neg a,place,decide_eq_false b,Bool.false_and]

theorem shape (m u v : Bool) : panel m u v<2^156 :=
  (show ∀ p q r : Bool, panel p q r<2^156 by decide +kernel) m u v

theorem clear (m u v : Bool) (tail : Nat) (i : Int) (l : 156<i) (h : i≤725) :
    input m u v tail i=false := by
  have s : (panel m u v).testBit (i-1).toNat=false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (shape m u v)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [input,start,state,if_neg (by omega),Nat.testBit_or,s,Nat.testBit_shiftLeft,
    decide_eq_false (by omega : ¬725≤(i-1).toNat),Bool.false_and,Bool.or_false]

variable {z w : Row} {m u v : Bool}

private def ref (t : Nat) :=
  if t<168 then run (start (seed false)) t else run (start (stage false false)) (t-168)

private theorem blind (h : Loaded z m u v) (a b : Bool) (t : Nat) (l : 144≤t) (r : t<278) :
    Same (path z a b t) (ref t) 32 := by
  rw [path,ref]
  by_cases lo : t<168
  · rw [if_pos lo,if_pos lo]
    exact ((Prefix.same h).flow (by omega)).trans
      (compare (enter m u v).1 (source false).1 (k:=144) (n:=24)
        (enter m u v).2.2.2 t l lo)
  rw [if_neg lo,if_neg lo]
  have k : Same (run (out z a) (t-168)) (run (start (stage false false)) (t-168)) 32 :=
    ((h.outbound a).same.flow (by omega)).trans
      (compare (relay m u v a).1 (outbound false false).1 (k:=0) (n:=112)
        (relay m u v a).2.2.2.2 _ (by omega) (by omega))
  by_cases p : t<275
  · rw [if_pos p];exact k
  rw [if_neg p]
  have diff : Same (back z a b) (run (out z a) 107) 34 :=
    fun j hj => if_neg (by omega)
  have eq := diff.flow (by omega : t-275+32≤34)
  rw [←run_add,show 107+(t-275)=t-168 by omega] at eq
  exact eq.trans k

theorem independent {n p q : Bool} (h : Loaded z m u v) (g : Loaded w n p q)
    (a b c d : Bool) (t : Nat) (l : 144≤t) (r : t<278) (i : Int) (e : i≤32) :
    path z a b t i=path w c d t i :=
  ((blind h a b t l r).trans (blind g c d t l r).symm) i e

theorem same {n p q : Bool} (h : Loaded z m u v) (g : Loaded w n p q)
    (t : Nat) (l : 144≤t) (r : t<278) (i : Int) (e : i≤32) :
    run z t i=run w t i := by
  rw [←h.natural,←g.natural]
  exact independent h g _ _ _ _ _ l r _ e

theorem computer (m u v : Bool) (tail : Nat) :
    run (input m u v tail) 168 55=v ∧ run (input m u v tail) 275 35=op m u v ∧
    First (input m u v tail) (due m u v v) (op m u v) :=
  ⟨(loaded m u v tail).send,(loaded m u v tail).storage,(loaded m u v tail).ordinary⟩

end Rule30.Quick.Dispatch.Feed.Relay.Remote
