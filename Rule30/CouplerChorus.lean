import Rule30.CouplerCurrentResult

/-! A sequence of increasingly deep returns. For each requested
finite run we can place the last opportunity first, at a multiple
of the highest power, and recover the earlier alignments by
divisibility. The sender itself runs without such choices. -/
namespace Rule30.Coupler.Chorus
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding bit
open Queue (launch)
open Queue.Fast (Clock raw)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live pulse First)
open Return (prog)
open Beacon (Fires)
open Surge (mark scale rank)
open Current (clock line pin time stamp span epoch station hops Hear Report range)
open QueueVeto.FuseLine (relay)
set_option maxHeartbeats 410000
set_option maxRecDepth 6200
set_option Elab.async false

def power (S q : Nat) := 79+39*(S*q)

def stepCount (S : Nat) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let q := stepCount S i
    q+2^power S q

def delay (S i : Nat) := S*stepCount S i
def depth (S i : Nat) := 79+39*delay S i
def trial (S n i : Nat) := n+13*stepCount S i

theorem first (S n : Nat) : trial S n 0=n := by simp [trial,stepCount]

theorem grows (S i : Nat) : stepCount S i<stepCount S (i+1) := by
  rw [stepCount]
  exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)

theorem later (S n i : Nat) : trial S n i<trial S n (i+1) := by
  have := grows S i
  unfold trial;omega

theorem deeper (S i : Nat) : depth S i≤depth S (i+1) := by
  have a := Nat.mul_le_mul_left S (Nat.le_of_lt (grows S i))
  unfold depth delay;omega

theorem prev {S m n i : Nat}
    (h : 2^depth S (i+1)∣m+trial S n (i+1)) :
    2^depth S i∣m+trial S n i := by
  have z := Nat.dvd_trans (Nat.pow_dvd_pow 2 (deeper S i)) h
  have u : trial S n (i+1)=trial S n i+2^depth S i*13 := by
    rw [trial,trial,stepCount]
    rw [Nat.mul_add,←Nat.add_assoc,Nat.mul_comm 13 (2^_)]
    rfl
  rw [u,←Nat.add_assoc] at z
  exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right _ _)).mpr z

theorem choose (S m N K : Nat) :
    ∃n,N≤n ∧ n<N+2^depth S K ∧
      ∀i,i≤K → 2^depth S i∣m+trial S n i := by
  let A := m+13*stepCount S K
  let b := 2^depth S K
  have e : 0<b := Nat.two_pow_pos _
  let v := (A+N+b-1)/b
  have w : A+N≤b*v ∧ b*v<A+N+b := by
    constructor
    · have g : A+N+b-1<b*v+b := by
        have t := Nat.mod_add_div (A+N+b-1) b
        have q := Nat.mod_lt (A+N+b-1) e
        unfold v;omega
      omega
    have t := Nat.mul_div_le (A+N+b-1) b
    unfold v;omega
  let n := b*v-A
  have u : b∣m+trial S n K := by
    refine ⟨v,?_⟩
    unfold trial n A;unfold A at w;omega
  have p (s : Nat) : 2^depth S (K-s)∣m+trial S n (K-s) := by
    induction s with
    | zero => exact u
    | succ s ih =>
      by_cases c : K≤s
      · rw [show K-(s+1)=K-s by omega];exact ih
      apply prev
      rw [show K-(s+1)+1=K-s by omega]
      exact ih
  refine ⟨n,by unfold n;omega,by change n<N+b;unfold n;omega,?_⟩
  intro i l
  simpa only [show K-(K-i)=i by omega] using p (K-i)

end Rule30.Coupler.Chorus
