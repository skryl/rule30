import Rule30.DoubleRelayOrbitInput

/-!
Finite exteriors after a positive phase advance. Editing a single
intermediate bit of the original X computation gives all signed
writes of the alternate input, with its own dyadic tap geometry.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit
open Ruler

variable {a k i b : Nat} {e : Cut}

theorem long (k : Nat) : lag k<cadence k := by
  unfold lag cadence
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 12+10*(k+1)=12+10*k+10 by omega,Nat.pow_add]
    omega

private theorem empty (t : Nat) : run (fun _ => false) t=(fun _ => false) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih];rfl

theorem finite (fa : a<2^k) (p : 0<b) (j : Int)
    (h : j< -base k-2*↑(cadence k*b:Nat) ∨ 10≤j) :
    input a k b j=false := by
  rcases h with lo | hi
  · have l : lag k≤cadence k*b :=
      Nat.le_trans (Nat.le_of_lt (long k)) (Nat.le_mul_of_pos_right _ p)
    have g (j : Int) (hj : j< -base k) : frame (seed a k) (lag k) j=false := by
      have v := (leading fa).west (j+base k) (by omega)
      rwa [alignment,Int.add_sub_cancel] at v
    rw [input,show cadence k*b=lag k+(cadence k*b-lag k) by omega,Ruler.add]
    let t := cadence k*b-lag k
    have f : frame (fun _ => false) t j=false := by rw [frame,empty]
    refine Eq.trans ?_ f
    apply light_cone
    intro s _ hs
    exact g _ (by omega)
  · have r := equal a k b 0 j (by unfold base;omega)
    rw [combine,Nat.add_zero] at r
    rw [r,seed,if_neg (by omega),if_neg (by omega)]

theorem newValue (fa : a<2^k) (j : i<k) : (a ^^^ 2^i)<2^k :=
  Nat.xor_lt_two_pow fa (Nat.pow_lt_pow_of_lt (by decide) j)

theorem rerouted (fa : a<2^k) (j : i<k) (ok : e=.restored → 2^i ∣ a) (n d : Nat) :
    let c := install (newValue fa j)
    let t := lag k+cadence k*recent n d+(c.arrival d+delay (c.side d))
    (run (changed (seed a k) i e) (t-tick i e) (c.tap d-base k+t) ^^ c.bias d) =
      (n.testBit d ^^ decide ((a ^^^ 2^i)=0)) := by
  let c := install (newValue fa j)
  let t := lag k+cadence k*recent n d+(c.arrival d+delay (c.side d))
  have p : tick i e≤t := by
    have := early j e
    unfold t lag
    omega
  change (run _ (t-tick i e) (c.tap d-base k+t) ^^ c.bias d)=_
  rw [genuine a j ok,Nat.add_sub_of_le p]
  exact cell (newValue fa j) n d

/-- A full zero-to-positive sign switch. The signed decoder uses
the tap positions found from each of the two actual launch rows. -/
theorem signs (j : i<k) (n w : Nat) (fit : n<2^w) :
    let z := install (a:=0) (k:=k) (Nat.two_pow_pos _)
    let u := install (newValue (a:=0) (Nat.two_pow_pos _) j)
    z.signed n w= -1-(n:Int) ∧ u.signed n w=n := by
  dsimp only
  rw [sign _ _ _ fit,sign _ _ _ fit]
  simp [show 2^i≠0 by have := Nat.two_pow_pos i;omega]

end Rule30.Two.SignedRelay.Restore.Orbit
