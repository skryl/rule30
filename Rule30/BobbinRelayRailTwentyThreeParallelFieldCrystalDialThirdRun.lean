import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialThirdGate

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
For an arbitrary number of complete rounds, the input literals return
before the next gate date. At each common date one cell is the signed
Toffoli target. A finite pulse train and the infinite eastern source
satisfy the same receiver law.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace Third
variable {p : Source} {a₀ b₀ c₀ : Bool}

def period (p : Source) (k : Nat) := 2^(k+(Wire.gap p k+2))
def round (p : Source) (k l : Nat) := 2^k+period p k*l
def due (p : Source) (k l : Nat) := time p (round p k l)+(later p k).toNat

theorem cycles (p : Source) (k : Nat) (a b c : Bool) (l : Nat) :
    ∀j<output p k+1,applyAt p (period p k*l) (load p k a b c) j=load p k a b c j := by
  induction l with
  | zero => intro j h;rw [Nat.mul_zero];rfl
  | succ l ih =>
    rw [Nat.mul_succ,Nat.add_comm (period p k*l),shift]
    intro j h
    have h' : j<pin p k+(Wire.gap p k+2) := by unfold Wire.gap output at *;have := inc p k;omega
    exact (fillLocalMany ih (route p (period p k)) j h).trans
      (Wire.restore (Wire.lower p k a false (suffix b c)) _ j h')

theorem before (h : Feeds p x n i) (d : drop x n=load p k a₀ b₀ c₀)
    (e : round p k l≤i) :
    ∀j<output p k+1,
      steps x (time p (round p k l)) (n+j)=flow p k a₀ b₀ c₀ j := by
  intro j hj
  change drop (steps x _) n _=_
  rw [arrive h e d,round,shift]
  exact fillLocalMany (cycles p k a₀ b₀ c₀ l) _ _ hj

theorem gate (h : Feeds p x n i) (d : drop x n=load p k a₀ b₀ c₀)
    (e : round p k l≤i) :
    steps x (due p k l) (n+output p k)=result p k a₀ b₀ c₀ := by
  have g := before h d e
  rw [due,←deliver]
  cases f : later p k
  · exact g _ (Nat.lt_succ_self _)
  rw [show true.toNat=1 by rfl,steps,if_pos rfl,output,←Nat.add_assoc,push,push]
  rw [g (pin p (k+1)) (by unfold output;omega)]
  have u (j : Nat) (hj : j≤2) :
    steps x (time p (round p k l)) (n+pin p (k+1)+j)=flow p k a₀ b₀ c₀ (pin p (k+1)+j) := by
    rw [Nat.add_assoc,g _ (by unfold output;omega)]
  rw [u 2 (by decide),u 1 (by decide)]

end Third

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
