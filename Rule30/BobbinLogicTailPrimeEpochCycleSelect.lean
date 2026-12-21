import Rule30.BobbinLogicTailPrimeEpochCycleCarry

/-!
Which phases hold or toggle the first higher digit? The schedule of
these actual writes has full period N. Some opposite phases select
opposite operations for every possible common word of higher digits.
The comparisons below pick visits on the same physical row.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle
open RingScan
open Ruler (frame)

set_option Elab.async false
set_option maxHeartbeats 3000000

variable {x : Row} {R : Nat → Nat} {r k i j : Nat}

def flip (x : Row) (R : Nat → Nat) (k : Nat) := request (digit x R k (k+1))

theorem Stations.period (h : Stations x R) (k i j : Nat) :
    flip x R k (i+2^(k+1)*j)=flip x R k i := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ,←Nat.add_assoc,flip,(h.anti k (k+1)).repeats];exact ih

theorem Stations.primitive (h : Stations x R) (a : i<2^(k+1)) (b : j<2^(k+1))
    (e : ∀t<2^(k+1), flip x R k (i+t)=flip x R k (j+t)) : i=j :=
  (h.anti k (k+1)).requests a b e

theorem Stations.write (h : Stations x R) (k i j : Nat) :
    upper x R k (i+1) 0 j=(upper x R k i 0 j ^^ flip x R k i) := by
  rw [←h.period k i j,flip,request,upper,upper,
    show i+1+2^(k+1)*j=i+2^(k+1)*j+1 by omega]
  simp

theorem Drive.recur (h : Drive x r 1 k) (i j : Nat) :
    Through (frame x (i+2^(k+1)*j)) (frame x i) r := by
  intro z l
  induction j with
  | zero => simp
  | succ j ih =>
    have a := h.period (i+2^(k+1)*j) z l
    rw [Nat.one_mul] at a
    rw [Nat.mul_succ,←Nat.add_assoc,←a,ih]

theorem Drive.phase (h : Drive x r 1 k) (i j : Nat) :
    Through (launch x k (i+2^(k+1)*j)) (frame x i) r := by
  intro z l
  let a := i+2^(k+1)*j
  change frame x (duration 1 k*a) z=_
  rw [duration,Nat.one_mul,Nat.add_mul,Nat.one_mul,Nat.add_comm,
    h.recur a a z l]
  exact h.recur i j z l

theorem Drive.pair (h : Drive x r 1 k) (i a b : Nat) :
    Rightmost (launch x k (i+2^(k+1)*a))
      (launch x k (i+2^k+2^(k+1)*b)) (-↑r) := by
  have q := h.half i
  rw [Nat.one_mul] at q
  constructor
  · rw [h.phase i a _ (by omega),h.phase (i+2^k) b _ (by omega)]
    exact q.1
  intro z l
  rw [h.phase i a _ (by omega),h.phase (i+2^k) b _ (by omega)]
  exact q.2 z l

/-- All chosen carry digits agree at the two launches. The
controllers differ on their last ray and agree farther east.
Unobserved data rays between the selected digits need not agree. -/
theorem Stations.select (h : Stations x R) (k : Nat) :
    ∃i<2^k,∀m,∀w : Fin (m+1) → Bool,
      ∃a<2^(m+1),∃b<2^(m+1),
        read (upper x R k i) (m+1) a=w ∧
        read (upper x R k (i+2^k)) (m+1) b=w ∧
        Rightmost (launch x k (i+2^(k+1)*a))
          (launch x k (i+2^k+2^(k+1)*b)) (-↑(R k)) ∧
        upper x R k (i+1) 0 a≠upper x R k (i+2^k+1) 0 b := by
  obtain ⟨i,l,q⟩ := (h.anti k (k+1)).switch
  refine ⟨i,l,?_⟩
  intro m w
  obtain ⟨a,e,u⟩ := (h.digits k i).find _ w
  obtain ⟨b,f,v⟩ := (h.digits k (i+2^k)).find _ w
  refine ⟨a,e,b,f,u,v,(h k).pair _ _ _,?_⟩
  have g : upper x R k i 0 a=upper x R k (i+2^k) 0 b := congrFun (u.trans v.symm) ⟨0,by omega⟩
  rw [h.write,h.write,g]
  exact fun z => q (Bool.xor_right_inj.mp z)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle
