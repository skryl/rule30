import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDial

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
At each half-period one new pin complements and every earlier pin
retains its value. The first k pins therefore encode the residue modulo
2^k, in general through a triangular change of coordinates.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

variable {p : Source}

theorem zero (p : Source) (i : Nat) : cell p 0 i=false := rfl

theorem low (p : Source) (k : Nat) : ∀i<pin p k,cell p (2^k) i=empty i := (before _ _).2.1

theorem cycle (p : Source) (k t : Nat) :
    ∀i<pin p k,cell p (t+2^k) i=cell p t i := by
  rw [add]
  exact fillLocalMany (low p k) (route p t)

theorem flip (p : Source) (k t : Nat) :
    cell p (t+2^k) (pin p k)= !cell p t (pin p k) := by
  have e := Machine.Fixed.delta (route p t) (low p k)
  rw [high,show empty (pin p k)=false by rfl] at e
  rw [add]
  exact (by decide : ∀u v : Bool,(u ^^ v)=(true ^^ false) → u= !v) _ _ e

theorem inc (p : Source) (k : Nat) : pin p k<pin p (k+1) := by
  by_cases l : pin p (k+1)≤pin p k
  · have a := high p (k+1)
    have m := Machine.Fixed.doubling (route p (2^k)) (low p k) _ (Nat.lt_succ_of_le l)
    rw [Nat.pow_succ,Nat.mul_two,add] at a
    exact False.elim (Bool.noConfusion (a.symm.trans m))
  omega

theorem monotone (p : Source) (h : j<k) : pin p j<pin p k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have e := inc p k
    by_cases h' : j=k
    · rwa [h']
    have := ih (by omega)
    omega

theorem reduce (p : Source) (k t : Nat) :
    ∀i<pin p k,cell p t i=cell p (t%2^k) i := by
  have e (v z : Nat) : ∀i<pin p k,cell p (v+2^k*z) i=cell p v i := by
    induction z with
    | zero => simp
    | succ z ih =>
      intro i l
      rw [Nat.mul_succ,←Nat.add_assoc,cycle p k _ _ l,ih i l]
  have g := e (t%2^k) (t/2^k)
  rwa [Nat.mod_add_div] at g

def Code (p : Source) (k i j : Nat) :=
  ∀r<k,cell p i (pin p r)=cell p j (pin p r)

theorem shrink (hi : i<2^(k+1)) (hj : j<2^(k+1)) (h : Code p (k+1) i j) :
    i%2^k=j%2^k → i=j := by
  have a : 0<2^k := Nat.pow_pos (by decide)
  rw [Nat.pow_succ] at hi hj
  have z := h k (by omega)
  have q (t : Nat) (l : t<2^k*2) : t=t%2^k ∨ t=t%2^k+2^k := by
    by_cases e : t<2^k
    · exact .inl (Nat.mod_eq_of_lt e).symm
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
    right
    rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by omega),Nat.add_comm]
  intro r
  rcases q i hi with e|e <;> rcases q j hj with f|f
  · omega
  · rw [f,←r,←e,flip] at z
    exact False.elim ((by decide : ∀b : Bool,b≠ !b) _ z)
  · rw [e,r,←f,flip] at z
    exact False.elim ((by decide : ∀b : Bool,b≠ !b) _ z.symm)
  omega

theorem unique (hi : i<2^k) (hj : j<2^k) (h : Code p k i j) : i=j := by
  induction k generalizing i j with
  | zero => simp at hi hj;omega
  | succ k ih =>
    apply shrink hi hj h
    apply ih (Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    intro r hr
    rw [←reduce p k _ _ (monotone p hr),←reduce p k _ _ (monotone p hr),h r (by omega)]

theorem decode : Code p k i j ↔ i%2^k=j%2^k := by
  constructor
  · intro h
    apply unique (p:=p) (Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    intro r hr
    rw [←reduce p k _ _ (monotone p hr),←reduce p k _ _ (monotone p hr),h r hr]
  intro e r hr
  rw [reduce p k i _ (monotone p hr),reduce p k j _ (monotone p hr),e]

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
