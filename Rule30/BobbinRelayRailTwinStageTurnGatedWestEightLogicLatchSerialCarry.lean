import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchSerialRun

/-!
The complemented register implements binary carry in pairs of visits.
An OR followed by a NAND propagates the old carry for unequal operands,
sets it on two ones and clears it on two zeros. The digit condition is
explicit. Any run also has a canonical pair of endogenous streams
obtained from its two sampled disjunctions. Their independence is not
assumed. Only the carry is certified at a physical register by these
lemmas. The sum in the prefix identity is an arithmetic expression.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Serial
set_option Elab.async false
set_option maxHeartbeats 1800000

def bit (w k : Nat) := !mark w k

def Receives (w k : Nat) (u v : Bool) :=
  operand w k=(u || v) ∧ operand w (k+1)= !(u && v)

variable {w : Nat} {x : Bool} {u v : Bool} {k : Nat}

theorem step (h : (state x).Holds (round w)) (a : Receives w k u v) :
    mark w (k+1)=(bit w k && (u || v)) ∧ bit w (k+2)=carry u v (bit w k) := by
  refine ⟨(next h k).trans (by rw [a.1]; rfl),?_⟩
  have t : ∀b u v : Bool, (!(!(b && (u || v)) && !(u && v)))=carry u v b := by decide
  rw [bit,next h (k+1),next h k,a.1,a.2]
  exact t _ _ _

theorem endogenous (h : (state x).Holds (round w)) (k : Nat) :
    let a := operand w k
    let b := !operand w (k+1)
    bit w (k+2)=carry (a || b) b (bit w k) := by
  have t : ∀x a b : Bool, (!(!(!x && a) && b))=carry (a || !b) (!b) (!x) := by decide
  dsimp only [bit]
  rw [next h (k+1),next h k]
  exact t _ _ _

/-- Little-endian numerical prefix. -/
def value (s : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => value s n+2^n*(s n).toNat

def sums (w k : Nat) (a b : Nat → Bool) (i : Nat) := low (a i) (b i) (bit w (k+2*i))

theorem account (w k : Nat) (a b : Nat → Bool) (n : Nat)
    (h : ∀i<n, bit w (k+2*i+2)=carry (a i) (b i) (bit w (k+2*i))) :
    value a n+value b n+(bit w k).toNat=
      value (sums w k a b) n+2^n*(bit w (k+2*n)).toNat := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    have e := ih (fun i l => h i (by omega))
    have p := congrArg (fun q => 2^n*q) (plus (a n) (b n) (bit w (k+2*n)))
    dsimp only at p
    rw [←h n (by omega),Nat.mul_add,←Nat.mul_assoc,Nat.mul_add,Nat.mul_add] at p
    rw [value,value,value,Nat.pow_succ,show k+2*(n+1)=k+2*n+2 by omega,sums]
    omega

theorem arithmetic (h : (state x).Holds (round w)) (k n : Nat) (a b : Nat → Bool)
    (r : ∀i<n, Receives w (k+2*i) (a i) (b i)) :
    value a n+value b n+(bit w k).toNat=
      value (sums w k a b) n+2^n*(bit w (k+2*n)).toNat :=
  account w k a b n (fun i l => (step h (r i l)).2)

theorem automatic (h : (state x).Holds (round w)) (k n : Nat) :
    let b := fun i => !operand w (k+2*i+1)
    let a := fun i => operand w (k+2*i) || b i
    value a n+value b n+(bit w k).toNat=
      value (sums w k a b) n+2^n*(bit w (k+2*n)).toNat := by
  dsimp only
  apply account
  exact fun i _ => endogenous h (k+2*i)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Serial
