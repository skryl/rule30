import Rule30.BobbinRelayRailTwentyThreeParallelField

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A finite trace certificate lifts through arbitrarily many copies
of a carrier. It can cross between two different carriers of the
same duration. The post-transfer stock is arbitrary.
-/

namespace Field.Crystal
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}
def film (p : Trace) (i : Nat) (u : Trace) := (Twin.train p [] i).reverse++u

def Piece (u v : Trace) (l w : Nat) :=
  ∀ {x : Tape} {n : Nat}, 2≤n → Future x n u → Window x n l w.testBit → Future x (n+l) v

theorem piece (h : 4≤u.length) (e : examine l w [] u v=true) : Piece u v (l+2) w := by
  intro x n hn q p
  rw [past_irrelevant h _ _ _ (trace x n 4)] at e
  exact examine_ok hn p rfl q e

theorem Piece.join (p : Piece u v l (w % 2^l)) (q : Piece v z m (w >>> l)) :
    Piece u z (l+m) w := by
  intro x n hn u e
  have f : Window x n l (w % 2^l).testBit := by
    intro j hj
    simp [e _ (by omega : j<l+m),Nat.testBit_mod_two_pow,hj]
  rw [←Nat.add_assoc]
  apply q (by omega) (p hn u f)
  intro j hj
  rw [Nat.add_assoc,e _ (by omega),Nat.testBit_shiftRight]

theorem Piece.lift (q : Piece u v l w) (e : Steady a b w l) (d : a.length=b.length)
    (i : Nat) : Piece (film a i u) (film b i v) l w := by
  intro x n hn h z
  obtain ⟨p,r⟩ := Live.split h
  have eq : (Twin.train a [] i).length=(Twin.train b [] i).length := by rw [train_len,train_len,d]
  have z' : Window (steps x (Twin.train a [] i).length) n l w.testBit := by
    intro j hj
    change drop (steps x _) n j=_
    rw [Repeat.before,show trace _ _ _=_ from p,fillLocalMany (x:=drop x n) (y:=w.testBit) z _ j hj]
    exact e.still i j hj
  have f := e.periods z' i p
  have c : Future x (n+l) (Twin.train b [] i).reverse := by
    rw [Future,List.length_reverse,List.reverse_reverse,←eq]
    rw [At,←eq] at f
    exact f
  apply c.join
  rw [List.length_reverse,←eq]
  exact q hn r z'

def plate (l w : Nat) (u : Trace) (s : Tape) :=
  Rec.concat w.testBit l (Repeat.unscan u.reverse s)

theorem Piece.clock (e : Piece u (v++z) l w) (hn : 2≤n) (h : Future x n u)
    (d : drop x n=plate l w v s) :
    Future (steps x v.length) (n+l) z ∧ drop (steps x v.length) (n+l)=s := by
  obtain ⟨a,r⟩ := Stage.unpack d
  have y := e hn h a
  rw [←List.reverse_reverse v] at y
  obtain ⟨t,g⟩ := Live.split y
  rw [At,List.length_reverse] at t
  rw [List.length_reverse] at g
  exact ⟨g,by rw [Repeat.before,t,r,Repeat.packed]⟩

end Field.Crystal

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
