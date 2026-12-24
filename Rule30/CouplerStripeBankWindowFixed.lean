import Rule30.CouplerStripeBankWindowMeet

/-! The time obstruction is exact for a given rank. Even allowing either of the first two ranks cannot hide a change of minimum in the literal program. -/
namespace Rule30.WriteChain.Bank.Window
open Duplex (Bits)
open Carrier (Agree ray background)
open Strip.Head.Train.Compare.Order
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed displacement target tap)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

open Link (duration time waitFor code port referenceRow wire input)

def assemble (p : Bits) (xs : List Bits) (d a b n : Nat) (w : Nat → Bool) :=
  let t := duration xs d a b
  Bridge.join (wire (referenceRow p xs) (waitFor xs)) (target t n w) t
    (input p xs d a b) (port (waitFor xs))

variable {p : Bits} {xs : List Bits} {d a b a' b' n m : Nat} {w z : Nat → Bool}

theorem past (h : Link.schedule p xs d) (a b n : Nat) (w : Nat → Bool)
    (s : Nat) (e : s<duration xs d a b) :
    Bridge.pair (Bridge.east (assemble p xs d a b n w) s)=
      wire (referenceRow p xs) (waitFor xs) s := by
  dsimp only [assemble]
  rw [Bridge.follows]
  exact (Link.timing h a b).before s e

theorem wait (xs : List Bits) (d a b a' b' : Nat) (l : min a b<min a' b') :
    duration xs d a b<duration xs d a' b' := by
  have e : time d a b<time d a' b' :=
    Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ l) (positive d)
  unfold Link.duration
  omega

theorem necessary (h : Link.schedule p xs d) (l : min a b<min a' b')
    (eq : Agree 0 (assemble p xs d a b n w) (assemble p xs d a' b' m z)) :
    tap m=tap n+2*(duration xs d a' b'-duration xs d a b) := by
  have u := wait xs d _ _ _ _ l
  apply distance eq _ (Nat.le_of_lt u) (r:=Link.answer p xs (test a b)) (s:=Link.answer p xs (test a' b'))
    (w:=w) (z:=z)
  · exact Link.live h a b n w
  · exact Link.live h a' b' m z
  intro i e
  rw [past h a b n w i e,past h a' b' m z i (by omega)]

theorem single (h : Link.schedule p xs d) (l : min a b<min a' b') :
    ¬Agree 0 (assemble p xs d a b n w) (assemble p xs d a' b' n z) := by
  intro eq
  have e := necessary h l eq
  have u := wait xs d _ _ _ _ l
  omega

theorem separated (h : Link.schedule p xs d) (l : min a b<min a' b')
    (i : n≤1) (j : m≤1) :
    ¬Agree 0 (assemble p xs d a b n w) (assemble p xs d a' b' m z) := by
  intro eq
  have e := necessary h l eq
  have u := wait xs d _ _ _ _ l
  have r (k : Nat) (v : k≤1) : tap k=30 ∨ tap k=118 := by
    rcases show k=0 ∨ k=1 by omega with rfl|rfl
    · exact Or.inl Bridge.Bank.Shield.firstRank
    exact Or.inr Bridge.Bank.Shield.secondRank
  have g := r n i
  have f := r m j
  have a (x y : Nat) : duration xs d x y=6*(2^d*(min x y+1))+waitFor xs := by
    rw [Link.duration,time,visit,period,Nat.mul_assoc]
  rw [a,a] at e u
  omega

end Rule30.WriteChain.Bank.Window
