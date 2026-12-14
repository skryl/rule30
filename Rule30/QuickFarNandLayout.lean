import Rule30.QuickFarNand
import Rule30.QuickRelayLayout

/-!
The three raw cells and arbitrary finite continuation are disjoint.
All sites through 32 agree for a 136-tick interval, including the
two later relay events. The first report returns the computed value
to the original controller. It feeds back into a pair of NAND inputs.
-/
namespace Rule30.Quick.Dispatch.Feed.Relay.Far
open Return (Safe start half)

def input (v u w : Bool) (tail : Nat) := start (panel v u w ||| (tail <<< 781))

theorem loaded (v u w : Bool) (tail : Nat) : Loaded (input v u w tail) v u w :=
  withTail _ _ _

private theorem place (i k : Nat) (u : Bool) :
    (u.toNat <<< k).testBit i=(decide (i=k) && u) := by
  cases u
  · simp
  rw [Bool.toNat_true,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
  simp [eq_comm]

theorem layout (v u w : Bool) (tail : Nat) (i : Int) :
    input v u w tail i=if i=2 then v else if i=172 then u else if i=173 then w
      else input false false false tail i := by
  rw [input,input,start,start,state,state]
  by_cases e : i=2
  · subst i
    rw [if_pos rfl,if_neg (by decide),Nat.testBit_or,panel,Nat.testBit_or,Nat.testBit_or,
      Nat.testBit_or,seed,set_bit,if_pos (by decide),place,place,
      Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
    simp
  rw [if_neg e]
  by_cases f : i=172
  · subst i
    rw [if_pos rfl,if_neg (by decide),Nat.testBit_or,panel,Nat.testBit_or,Nat.testBit_or,
      Nat.testBit_or,seed,set_bit,if_neg (by decide),place,place,
      Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
    simp [show (0x83d162f5:Nat).testBit 171=false by decide,show (1:Nat).testBit 7=false by decide]
  rw [if_neg f]
  by_cases g : i=173
  · subst i
    rw [if_pos rfl,if_neg (by decide),Nat.testBit_or,panel,Nat.testBit_or,Nat.testBit_or,
      Nat.testBit_or,seed,set_bit,if_neg (by decide),place,place,
      Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
    simp [show (0x83d162f5:Nat).testBit 172=false by decide,show (1:Nat).testBit 8=false by decide]
  rw [if_neg g]
  split
  · rfl
  have a : (i-1).toNat≠1 := by omega
  have b : (i-1).toNat≠171 := by omega
  have c : (i-1).toNat≠172 := by omega
  simp only [panel,Nat.testBit_or,seed,set_bit,if_neg a,place,
    decide_eq_false b,decide_eq_false c,Bool.false_and]

theorem shape : ∀ v u w : Bool, panel v u w<2^173 := by decide +kernel

theorem clear (v u w : Bool) (tail : Nat) (i : Int) (l : 173<i) (h : i≤781) :
    input v u w tail i=false := by
  have s : (panel v u w).testBit (i-1).toNat=false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (shape v u w)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [input,start,state,if_neg (by omega),Nat.testBit_or,s,Nat.testBit_shiftLeft,
    decide_eq_false (by omega : ¬781≤(i-1).toNat),Bool.false_and,Bool.or_false]

variable {z : Row} {v u w : Bool}

private def ref (t : Nat) :=
  if t<168 then run (start (packet false false false false)) (t-8)
  else run (start (gate false false false false false)) (t-168)

private theorem blind (h : Loaded z v u w) (q a b : Bool) (t : Nat) (l : 144≤t) (r : t<280) :
    Same (path z q a b t) (ref t) 32 := by
  rw [path,if_neg (by omega),ref]
  by_cases lo : t<168
  · rw [if_pos lo]
    have s : Same (run (send z q) (t-8))
        (run (start (packet false false false false)) (t-8)) 32 :=
      ((h.firstLeg q).same.flow (by omega)).trans
        (compare (forward v u w q).1 (forward false false false false).1 (k:=136) (n:=24)
          (forward v u w q).2.2.2 (t-8) (by omega) (by omega))
    by_cases y : t<163
    · rw [if_pos y,show t-7=1+(t-8) by omega,adjusted]
      exact s
    rw [if_neg y,if_pos (by omega)]
    have f := adjust_same (send z q) 155 72 a (by omega : t-163+32≤72)
    rw [show 155+(t-163)=t-8 by omega] at f
    exact f.trans s
  rw [if_neg lo,if_neg (by omega)]
  have s : Same (run (join z q a) (t-168))
      (run (start (gate false false false false false)) (t-168)) 32 :=
    ((h.secondLeg q a).same.flow (by omega)).trans
      (compare (combine v u w q a).1 (combine false false false false false).1
        (k:=0) (n:=112) (combine v u w q a).2.2.2 _ (by omega) (by omega))
  by_cases f : t<274
  · rw [if_pos f,show t-163=5+(t-168) by omega,adjusted]
    exact s
  rw [if_neg f]
  have e := adjust_same (join z q a) 106 50 b (by omega : t-274+32≤50)
  rw [show 106+(t-274)=t-168 by omega] at e
  exact e.trans s

theorem independent {z' : Row} {v' u' w' : Bool}
    (h : Loaded z v u w) (g : Loaded z' v' u' w') (q a b q' a' b' : Bool)
    (t : Nat) (l : 144≤t) (r : t<280) (i : Int) (e : i≤32) :
    path z q a b t i=path z' q' a' b' t i :=
  ((blind h q a b t l r).trans (blind g q' a' b' t l r).symm) i e

theorem same {z' : Row} {v' u' w' : Bool} (h : Loaded z v u w) (g : Loaded z' v' u' w')
    (t : Nat) (l : 144≤t) (r : t<280) (i : Int) (e : i≤32) :
    run z t i=run z' t i := by
  rw [←h.natural,←g.natural]
  exact independent h g _ _ _ _ _ _ _ l r _ e

theorem Loaded.computer (h : Loaded z v u w) :
    run z 7 166=(u||w) ∧ run z 163 73=v ∧ run z 274 51=nand v (u||w) ∧
    First z (due v u w) (nand v (u||w)) := by
  have e := h.near (u||w)
  have f := h.nand_gate (u||w) v
  rw [h.natural_send,←run_add] at e
  rw [h.natural_join,←run_add] at f
  exact ⟨h.far,e,f,h.ordinary⟩

theorem computer (v u w : Bool) (tail : Nat) :
    run (input v u w tail) 7 166=(u||w) ∧ run (input v u w tail) 163 73=v ∧
    run (input v u w tail) 274 51=nand v (u||w) ∧
    First (input v u w tail) (due v u w) (nand v (u||w)) :=
  (loaded v u w tail).computer

theorem nand_bit (v u : Bool) (tail : Nat) :
    First (input v u false tail) (due v u false) (nand v u) := by
  have h := (loaded v u false tail).ordinary
  rwa [Bool.or_false] at h

end Rule30.Quick.Dispatch.Feed.Relay.Far
