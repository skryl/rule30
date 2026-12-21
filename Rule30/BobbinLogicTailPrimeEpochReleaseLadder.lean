import Rule30.BobbinLogicTailPrimeEpochReleaseDelay

/-!
One hierarchy for every source and assignment. Its low cell is at
offset five. The kth choice of receiver places just the wire and
target after that digit and uses zero everywhere farther west.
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

variable {α : Type} {n k : Nat} {R : Nat → Nat}

def stock := (19:Nat).testBit

structure Ladder (R : Nat → Nat) : Prop where
  hit : ∀k, Hit stock k (R k)
  grows : ∀k,R k<R (k+1)
  low : ∀k,k+5≤R k
  high : ∀k,R k≤82+96*2^k

private theorem base (h : Hit stock 0 n) : 5≤n := by
  have q := (h.mark 0 false).2
  have z : Same 8 stock (raw 0 false).testBit := fun _ _ => rfl
  have g : ∀j : Fin 5,
      (code (pos 1) 0 false false).testBit j.val=
      (code (pos 0) 0 false false).testBit j.val := by decide +kernel
  by_cases l : n<5
  · have e := (action z 1 false n (by omega)).trans
      ((g ⟨n,l⟩).trans (action z 0 false n (by omega)).symm)
    exact False.elim (q e)
  omega

theorem ladder : ∃R : Nat → Nat,Ladder R := by
  have h : Edge stock 4 := by
    refine ⟨by decide,?_⟩
    intro j l
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 19<2^5)
      (Nat.pow_le_pow_right (by decide : 0<2) l))
  obtain ⟨R,f,_⟩ := levels h
  refine ⟨R,fun k => (f k).2.1,fun k => (f k).2.2,?_,fun k => (f k).1⟩
  intro k
  induction k with
  | zero => exact base (f 0).2.1
  | succ k ih => have := (f k).2.2;omega

theorem Ladder.digits (h : Ladder R) (b : Bool) : EpochCycle.Digits (digitsAt stock R b) :=
  fun k i => ((h.hit k).mark i b).2

theorem Ladder.classes (h : Ladder R) (b : Bool) (k i j : Nat) :
    EpochCycle.read (digitsAt stock R b) k i=EpochCycle.read (digitsAt stock R b) k j ↔
    i%2^k=j%2^k := (h.digits b).exact k i j

def unit (r : Formula α) (k n : Nat) (v : α → Bool) (d y : Bool) :=
  board v (scale r k) .zero (attach stock n d y Switch.zero)

theorem Ladder.wiring (h : Ladder R) (r : Formula α) (k : Nat) :
    let u := scale r k
    let m := boundary u .zero
    let n := R k
    (∀v d y,
      let x := unit r k n v d y
      (∀z : Int, 0<z → x z=false) ∧
      (∀j≤n, x (-↑(m+j:Nat))=stock j) ∧
      x (-↑(m+(n+1):Nat))=d ∧ x (-↑(m+(n+2):Nat))=y ∧
      (∀j, x (-↑(m+(n+3+j):Nat))=false)) ∧
    (∀j<m, ∃p : Rule30.Complexity.Positive.Pin α,∀v d y,
      unit r k n v d y (-↑j)=Rule30.Complexity.Positive.load v p) ∧
    n+3≤85+96*2^k := by
  refine ⟨?_,?_,by have := h.high k;omega⟩
  · intro v d y
    obtain ⟨l,p,q,t⟩ := placed stock (R k) d y Switch.zero
    refine ⟨east _ _ _ _,fun j a => (west _ _ _ _ _).trans (l _ (by omega)),
      (west _ _ _ _ _).trans p,(west _ _ _ _ _).trans q,?_⟩
    intro j
    exact (west _ _ _ _ _).trans (congrFun t j)
  intro j l
  obtain ⟨p,q⟩ := pin (scale r k) .zero j l
  exact ⟨p,fun v d y => q v _⟩

theorem Ladder.repeated (h : Ladder R) (r : Formula α) (k : Nat) :
    ∃e : Bool,∀g : Nat, 4*g≤k+3 →
      ∃ (a p c l : Bool) (m : Bool → Bool), ∀ (v : α → Bool) (d y : Bool),
        let u := scale r k
        let n := R k
        let x := unit r k n v d y
        let t := tick (index v u .zero)+(e.toNat+2*g)
        let f := data x (boundary u .zero)
        f t n=(r.eval v ^^ l) ∧ f t (n+1)=(d ^^ m (r.eval v)) ∧
        f (t+1) (n+2)=(y ^^ signed a p c (r.eval v) d) := by
  obtain ⟨e,q⟩ := persistent (h.hit k) r
  refine ⟨e,?_⟩
  intro g L
  have l : e.toNat≤1 := by cases e <;> decide
  obtain ⟨a,p,c,z,m,f⟩ := q g (by have := h.low k;omega)
  exact ⟨a,p,c,z,m,fun v d y => f v d y Switch.zero⟩

end Field.Pair.Prime.Epoch.Half.Memory.Indexed
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
