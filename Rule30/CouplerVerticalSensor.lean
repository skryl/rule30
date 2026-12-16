import Rule30.CouplerVerticalTest

/-! The eastern exclusion check used by the single-column receiver. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
namespace Vertical

private theorem cell (x : Row) (j : Int) : Has x j 1 (x j).toNat := by
  intro i h
  rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
  cases x j <;> decide

variable {x : Row} {t z v n i m : Nat}

private theorem nextRow (l : Lower x 0 t) (h : Has x (0+1) 13 z) :
    Has (step x) (0+1) 13 (next t z (x (0+1+↑(13:Nat)))) := by
  have c := cell x 0
  rw [l.current] at c
  have a := (c.append (h.append (cell x _))).after (m:=13) 1 (by decide)
  intro j e
  rw [next,show 8192=2^13 by decide,Nat.testBit_mod_two_pow,decide_eq_true e,Bool.true_and]
  exact a j e

private theorem reject (l : Locked x 0 t) (h : Has x (0+1) 13 z) (r : remove n t z m v=true)
    (a : i<10) (q : m.testBit i=true)
    (g : ∀u<n, run x u (0+1+↑i)=v.testBit u) : False := by
  induction n generalizing t z m v x with
  | zero =>
    rw [remove,beq_iff_eq] at r
    simp [r] at q
  | succ n ih =>
    have f : (filterBits v z m).testBit i=true := by
      have e := (h i (by omega)).trans (g 0 (by omega))
      rw [filterBits,Nat.testBit_and,q,Bool.true_and]
      cases b : v.testBit 0
      · rw [if_neg (by decide),Nat.testBit_xor,e,b,show 1023=2^10-1 by decide,
           Nat.testBit_two_pow_sub_one,decide_eq_true a]
        decide
      rw [if_pos rfl,e,b]
    rw [remove,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at r
    have k := r.resolve_left fun u => by simp [u] at f
    refine ih l.step.2 (nextRow l.1 h) (v:=v >>> 1) (m:=filterBits v z m) ?_ f ?_
    · cases x (0+1+↑(13:Nat))
      · exact k.1
      exact k.2
    intro u l
    rw [Nat.testBit_shiftRight,← g _ (by omega),run_add]
    rfl

theorem excluded (l : Locked x 0 t) (a : i<10)
    (g : ∀u<14, run x u (0+1+↑i)=code.testBit u) : False := by
  obtain ⟨f,z,e,h⟩ := l
  obtain ⟨v,c,w⟩ := Ancestry.tailPair x (0+1+↑(11:Nat))
  have y : Locked x 0 (t%13) := ⟨f.phase (by omega),z,by simpa using e,h⟩
  exact reject y (h.append w) (removed ⟨t%13,by omega⟩ _ e v c) a
    (by rw [show 1023=2^10-1 by decide,Nat.testBit_two_pow_sub_one,decide_eq_true a])
    (fun u k => g u (by omega))

end Vertical
end Rule30.Coupler
