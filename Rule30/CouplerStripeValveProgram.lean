import Rule30.CouplerStripeBridgeResult

/-! Encode all incoming pin values in a single register phase.
Later choices of phase bits leave every earlier commanded pin
unchanged, despite the different meeting times. -/
namespace Rule30.WriteChain.Valve
open Strip (stripe high low alternating)
open Halo (Start Rim Near Mark Span)
open Abacus
open Bridge
open Forge (focus)
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def feed (n a k : Nat) := Bridge.pin (field n a 1) k

theorem higher {n k : Nat} (a : Nat) (p : k<width n) :
    feed n (a+2^k) k=(!feed n a k) := by
  have h := (active n a 1).write p
  have z := (active n (a+2^k) 1).write p
  have g := warm 1 p
  rw [feed,feed,z.incoming,h.incoming,RawCounter.target,RawCounter.target,
    show stamp (base n 1+(a+2^k)) k=stamp (base n 1+a) k+2^k by unfold stamp;omega]
  exact (Counter.clock k).flip _ (show Counter.ready k≤stamp (base n 1+a) k by
    unfold stamp;omega)

theorem lower {n k i : Nat} (a : Nat) (p : k<width n) (l : i<k) :
    feed n (a+2^k) i=feed n a i := by
  have e : i<width n := Nat.lt_trans l p
  have h := (active n a 1).write e
  have z := (active n (a+2^k) 1).write e
  have g := warm 1 p
  have u := Counter.increasing l
  rw [feed,feed,z.incoming,h.incoming,RawCounter.target,RawCounter.target,
    show stamp (base n 1+(a+2^k)) i=stamp (base n 1+a) i+2^k by unfold stamp;omega]
  exact ((Counter.clock k).prior.later
    (show Counter.ready k≤stamp (base n 1+a) i by unfold stamp;omega)) _ (by omega)

def encode (n : Nat) (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let a := encode n f k
    if Counter.read (stamp (base n 1+a) k) (Counter.tap k)=f k then a else a+2^k

theorem bounded (n : Nat) (f : Nat → Bool) (k : Nat) : encode n f k<2^k := by
  induction k with
  | zero => simp [encode]
  | succ k ih =>
    rw [encode,Nat.pow_succ]
    split <;> omega

theorem program (n : Nat) (f : Nat → Bool) {k : Nat} (p : k≤width n) :
    ∀i<k,feed n (encode n f k) i=f i := by
  induction k with
  | zero => intro i l;omega
  | succ k ih =>
    intro i l
    let a := encode n f k
    have q : feed n a k=Counter.read (stamp (base n 1+a) k) (Counter.tap k) := by
      rw [feed,((active n a 1).write (k:=k) p).incoming,Counter.read_eq]
      rfl
    rw [encode]
    by_cases e : i=k
    · subst i
      split
      · exact q.trans (by assumption)
      rw [higher _ p,q]
      exact (show ∀x y : Bool,x≠y → (!x)=y by decide) _ _ (by assumption)
    have h := ih (by omega) i (by omega)
    split
    · exact h
    rw [lower _ p (by omega)]
    exact h

end Rule30.WriteChain.Valve
