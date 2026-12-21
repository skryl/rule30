import Rule30.BobbinLogicTailPrimeEpochReleaseAction
import Rule30.BobbinLogicTailPrimeEpochCycleWords

/-!
The first differing cell under any dyadic clock advance is a
complemented digit. Both marker choices preserve every such position,
including the high positions outside the explicit address arithmetic.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Indexed
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open SixPulse Command Release
open Rule30.Pulse.Five (Formula)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

variable {x y z s : Tape} {m n d i k : Nat}

def Impact (x y : Tape) (n : Nat) := Same n x y ∧ x n≠y n

theorem Impact.advance (h : Impact x y n) (q : Trace) :
    Impact (fillTrace q x) (fillTrace q y) n := by
  have g : Same n (fillTrace q x) (fillTrace q y) := fillLocalMany h.1 q
  refine ⟨g,fun e => h.2 ?_⟩
  have p := Machine.Fixed.delta q h.1
  rw [e,Bool.xor_self] at p
  exact (show ∀ a b : Bool, false=(a ^^ b) → a=b by decide) _ _ p

private theorem search (x y : Tape) (m : Nat) :
    Same m x y ∨ ∃n<m, Impact x y n := by
  induction m with
  | zero => left;intro j l;omega
  | succ m ih =>
    rcases ih with h|⟨n,l,g⟩
    · by_cases p : x m=y m
      · left
        intro j l
        by_cases q : j<m
        · exact h _ q
        rwa [show j=m by omega]
      exact Or.inr ⟨m,by omega,h,p⟩
    exact Or.inr ⟨n,by omega,g⟩

def Hit (s : Tape) (k n : Nat) :=
  Impact (elapsed (2^k) (fillTrace prep s)) (fillTrace prep s) n

theorem first (h : Edge s d) (k : Nat) :
    ∃n≤d+78+96*2^k,Hit s k n := by
  have g := h.walk prep
  rw [show prep.length=39 by rfl] at g
  have e := g.walk (Twin.train body [] (2^k))
  rw [Twin.train_len,List.length_nil,Nat.add_zero (body.length*2^k),show body.length=48 by rfl,
    show 2*(48*2^k)=96*2^k by omega] at e
  rcases search (elapsed (2^k) (fillTrace prep s)) (fillTrace prep s)
      (d+78+96*2^k+1) with p|⟨n,l,a⟩
  · have pos : 0<2^k := Nat.pow_pos (by decide)
    have q := p (d+78+96*2^k) (by omega)
    rw [g.2 _ (by omega)] at q
    exact False.elim (Bool.noConfusion (e.1.symm.trans q))
  exact ⟨n,by omega,a⟩

theorem Hit.grows (h : Hit s k n) (g : Hit s (k+1) m) : n<m := by
  have e := Machine.Fixed.doubling (Twin.train body [] (2^k)) h.1
  have p : Same (n+1) (elapsed (2^(k+1)) (fillTrace prep s)) (fillTrace prep s) := by
    rw [Nat.pow_succ,Nat.mul_two,elapsed,append_train,fill_append]
    exact e
  exact Nat.lt_of_not_ge (fun l => g.2 (p m (by omega)))

theorem Hit.mark (h : Hit s k n) (i : Nat) (b : Bool) :
    Impact (result (i+2^k) b s) (result i b s) n := by
  have p : Impact (contact (i+2^k) s) (contact i s) n := by
    rw [contact,contact,show i+2^k+8=i+8+2^k by omega,elapsed,append_train,fill_append]
    exact Impact.advance h (Twin.train body [] (i+8))
  exact p.advance _

def digitsAt (s : Tape) (R : Nat → Nat) (b : Bool) (k i : Nat) :=
  result i b s (R k)

theorem levels (h : Edge s d) :
    ∃R : Nat → Nat, (∀k, R k≤d+78+96*2^k ∧ Hit s k (R k) ∧ R k<R (k+1)) ∧
      ∀b, EpochCycle.Digits (digitsAt s R b) := by
  let R := fun k => Classical.choose (first h k)
  have f (k : Nat) : R k≤d+78+96*2^k ∧ Hit s k (R k) := Classical.choose_spec (first h k)
  refine ⟨R,fun k => ⟨(f k).1,(f k).2,(f k).2.grows (f (k+1)).2⟩,?_⟩
  intro b k i
  exact ((f k).2.mark i b).2

end Field.Pair.Prime.Epoch.Half.Memory.Indexed
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
