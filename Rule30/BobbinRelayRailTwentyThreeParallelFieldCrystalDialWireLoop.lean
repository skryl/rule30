import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialWirePair

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Keeping two bare input cells may change the period between uses. The
intervening width gives a bound on the new period. Earlier phases still
return precisely, so the same physical target is used at every return.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace Wire
variable {p : Source} {a₀ b₀ : Bool}

def gap (p : Source) (k : Nat) := pin p (k+1)+1-pin p k
def span (p : Source) (k : Nat) := 2^(k+gap p k)
def tick (p : Source) (k l : Nat) (c : Bool) :=
  span p k*l + if c then 2^k else 0

theorem restore (h : ∀j<pin p k,s j=false) (m : Nat) :
    ∀j<pin p k+m,applyAt p (2^(k+m)) s j=s j := by
  induction m with
  | zero =>
    intro j l
    have e : ∀j<pin p k,s j=empty j := h
    have g := fillLocalMany e (route p (2^k)) j l
    exact g.trans ((low p k _ l).trans (e _ l).symm)
  | succ m ih =>
    rw [←Nat.add_assoc,←Nat.add_assoc, Nat.pow_succ,Nat.mul_two,shift]
    exact Machine.Fixed.doubling _ ih

theorem cycles (p : Source) (k : Nat) (a b : Bool) (s : Tape) (l : Nat) :
    ∀j<pin p (k+1)+1,applyAt p (span p k*l) (load p k a b s) j=load p k a b s j := by
  induction l with
  | zero => intro j h;rw [Nat.mul_zero];rfl
  | succ l ih =>
    rw [Nat.mul_succ,Nat.add_comm (span p k*l),shift]
    intro j h
    have h' : j<pin p k+gap p k := by unfold gap;have := inc p k;omega
    exact (fillLocalMany ih (route p (span p k)) j h).trans
      (restore (lower p k a b s) _ j h')

theorem gate (h : Feeds p x n i) (d : drop x n=load p k a₀ b₀ s)
    (l : Nat) (c : Bool) (e : tick p k l c≤i) :
    steps x (time p (tick p k l c)) (n+pin p (k+1))=
      (b₀ ^^ ((a₀ ^^ polarity p k) && c)) := by
  change drop (steps x _) n _=_
  rw [arrive h e d,tick,Nat.add_comm,shift]
  have g := fillLocalMany (cycles p k a₀ b₀ s l)
    (route p (if c then 2^k else 0)) _ (Nat.lt_succ_self _)
  refine g.trans ?_
  change applyAt p (if c then 2^k else 0) (load p k a₀ b₀ s) (pin p (k+1))=_
  cases c
  · change load p k a₀ b₀ s (pin p (k+1))=_
    rw [load,Rec.concat,if_neg (by omega),Rec.concat,if_pos (by omega)]
    simp
  rw [if_pos rfl,transfer,Bool.and_true]

end Wire

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
