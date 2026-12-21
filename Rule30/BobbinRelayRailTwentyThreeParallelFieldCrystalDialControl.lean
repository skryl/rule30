import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialRead

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A live order-2^k phase bit and a separate bare target cell. On each
of four successive quarter periods the target undergoes one of four
Boolean updates. The lower phase and all later material are independent
of the target's initial value. Neither is chosen using the pulse count.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

variable {p : Source} {a₀ b₀ : Bool}

def delta (p : Source) (k r : Nat) :=
  cell p (2^k+r) (pin p (k+1)) ^^ cell p r (pin p (k+1))

theorem alternate (p : Source) (k r : Nat) :
    delta p k (r+2^k)= !delta p k r := by
  rw [delta,delta,show 2^k+(r+2^k)=r+2^(k+1) by rw [Nat.pow_succ];omega,flip,
    Nat.add_comm (2^k) r]
  exact (by decide : ∀a b : Bool,((!a) ^^ b)= !(b ^^ a)) _ _

def phase (p : Source) (k : Nat) (a : Bool) := if delta p k 0=a then 0 else 2^k

theorem chosen (p : Source) (k : Nat) (a : Bool) : delta p k (phase p k a)=a := by
  rw [phase]
  split
  · assumption
  have h := alternate p k 0
  rw [Nat.zero_add] at h
  rw [h]
  exact (by decide : ∀a b : Bool,a≠b → (!a)=b) _ _ (by assumption)

theorem lower (p : Source) (k : Nat) (a : Bool) :
    cell p (phase p k a) (pin p k)=(a ^^ delta p k 0) := by
  rw [phase]
  split
  · rename_i h
    rw [zero,h,Bool.xor_self]
  rename_i h
  rw [high]
  exact (by decide : ∀a b : Bool,a≠b → true=(b ^^ a)) _ _ h

theorem periodic (p : Source) (k j l : Nat) :
    cell p (2^(k+1)*l+j) (pin p k)=cell p j (pin p k) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.mul_succ,Nat.add_right_comm,Nat.pow_succ,Nat.mul_two,←Nat.add_assoc,
      flip,flip,Bool.not_not]
    rwa [←Nat.mul_two,←Nat.pow_succ]

def date (k l : Nat) (c : Bool) := 2^(k+2)*l + if c then 2^k else 0

def install (p : Source) (k : Nat) (a b : Bool) (s : Tape) :=
  payload p (k+1) (phase p k a) (Rec.concat (fun _ => b) 1 s)

theorem control (h : Feeds p x n i) (d : drop x n=install p k a₀ b₀ s)
    (l : Nat) (c : Bool) (e : date k l c≤i) :
    steps x (time p (date k l c)) (n+pin p (k+1))=(b₀ ^^ (a₀ && c)) := by
  have g := literal h e d
  rw [date,Nat.add_assoc,periodic] at g
  change steps x (time p (date k l c)) (n+pin p (k+1))=
    (cell p ((if c then 2^k else 0)+phase p k a₀) (pin p (k+1)) ^^
    cell p (phase p k a₀) (pin p (k+1)) ^^ b₀) at g
  rw [g]
  cases c
  · simp
  change (delta p k (phase p k a₀) ^^ b₀)=(b₀ ^^ (a₀ && true))
  rw [chosen,Bool.and_true,Bool.xor_comm]

theorem state (h : Feeds p x n i) (d : drop x n=install p k a₀ b₀ s)
    (l : Nat) (c : Bool) (e : date k l c≤i) :
    steps x (time p (date k l c)) (n+pin p k)=(a₀ ^^ delta p k 0 ^^ c) := by
  rw [read h e d _ (inc p k),date,Nat.add_assoc]
  rw [show 2^(k+2)*l=2^(k+1)*(2*l) by rw [Nat.pow_succ, Nat.mul_assoc],periodic]
  cases c
  · simp [lower]
  simp only [if_true,Bool.xor_true]
  rw [Nat.add_comm,flip,lower]

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
