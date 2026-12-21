import Rule30.BobbinLogicTailPrimeEpochForkMask

/-!
Convert mask certificates into statements about any physical prefix
in the left-moving frame. At the start and finish of each certified
interval the carrier is in phase zero.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
open Rule30.Carrier (ray Agree)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000


structure Holds (x : Row) (n w : Nat) : Prop where
  west : Agree (-1) x stock
  known : ∀j : Nat,j<n → x j=w.testBit j

def exactBand (n w : Nat) : Band := ⟨2^n-1,w⟩
def Covers (b : Band) (m v : Nat) :=
  b.mask%2^m=2^m-1 ∧ b.bits%2^m=v
def extra (n w : Nat) (u : Bool) := (w%2^n) ||| (u.toNat <<< n)

variable {x : Row} {n m w v t : Nat} {b : Band}

theorem Holds.initial (h : Holds x n w) : Fits x 0 (exactBand n w) := by
  refine ⟨by rw [Transit.Wake.start];exact h.west,?_⟩
  intro j l
  rw [exactBand,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at l
  exact h.known j l

theorem Covers.transfer (c : Covers b m v) (p : 3∣t) (h : Fits x t b) : Holds x m v := by
  refine ⟨?_,?_⟩
  · obtain ⟨k,rfl⟩ := p
    have z := h.west
    rw [show 3*k=0+3*k by omega,period,Transit.Wake.start] at z
    exact z
  intro j l
  have e : b.mask.testBit j=true := by
    have g := congrArg (fun z : Nat => z.testBit j) c.1
    dsimp only at g
    rwa [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,decide_eq_true l,
      Bool.true_and] at g
  rw [h.known _ e,←c.2,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]

theorem Holds.later (h : Holds x n w) (p : 3∣t)
    (c : Covers (motion (exactBand n w) t) m v) : Holds (ray x t) m v :=
  c.transfer p (h.initial.go t)

theorem Holds.extend (h : Holds x n w) : Holds x (n+1) (extra n w (x n)) := by
  refine ⟨h.west,?_⟩
  intro j l
  rw [extra,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow]
  by_cases d : j<n
  · simp [d,show ¬j≥n by omega,h.known j d]
  rw [show j=n by omega,Nat.sub_self]
  cases x n <;> simp

theorem Holds.trim (h : Holds x n w) (l : m≤n)
    (e : w%2^m=v) : Holds x m v := by
  refine ⟨h.west,?_⟩
  intro j p
  rw [h.known _ (by omega),←e,Nat.testBit_mod_two_pow,decide_eq_true p,Bool.true_and]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
