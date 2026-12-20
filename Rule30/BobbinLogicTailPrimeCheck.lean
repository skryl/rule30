import Rule30.BobbinLogicTailPrimeCore

/-!
A certificate splits a field into consecutive pieces. Every piece
establishes its output for all continuations of its input, using the
legal five-trit checker. Only the output of the final piece is timed.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 14000
set_option exponentiation.threshold 2048

variable {x : Tape} {n k m w : Nat} {u v : Trace}

abbrev Cut := Nat × Trace

def parts : Trace → Trace → List Cut → Nat → Nat → Bool
  | u,v,[],m,w => decide (2≤m) && Trio.cert u v (m-2) w
  | u,v,(l,t)::cs,m,w =>
      decide (l+2≤m) && Trio.cert u t l w &&
      parts t v cs (m-(l+2)) (w/2^(l+2))

theorem parts_ok {cs : List Cut} (hn : 2≤n) (a : Mark x n u)
    (p : Window x n m w.testBit) (q : parts u v cs m w=true) :
    Mark x (n+m) v := by
  induction cs generalizing n m w u with
  | nil =>
    rw [parts,Bool.and_eq_true,decide_eq_true_eq] at q
    have e : m-2+2=m := by omega
    have r := Trio.cert_ok hn a (by rw [e];exact p) q.2
    rw [e] at r
    exact r
  | cons c cs ih =>
    obtain ⟨l,t⟩ := c
    rw [parts,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at q
    have first : Window x n (l+2) w.testBit := fun i h => p i (by omega)
    have rest : Window x (n+(l+2)) (m-(l+2)) (w/2^(l+2)).testBit := by
      intro i h
      rw [Nat.add_assoc,p _ (by omega),Nat.testBit_div_two_pow,Nat.add_comm (l+2)]
    have r := ih (by omega) (Trio.cert_ok hn a first q.1.2) rest q.2
    rw [show n+(l+2)+(m-(l+2))=n+m by omega] at r
    exact r

theorem passive (a : Tile) (s : Tape) :
    Repeat.unscan history (place a s)=place a (Repeat.unscan history s) := by
  have e := steadyTile a
  rw [place,place,Race.Guard.Stable.unpack e.1]
  have equal : ∀i<rays a,(bits a).testBit i=fillTrace history (bits a).testBit i :=
    fun i h => (e.2 ⟨i,h⟩).symm
  funext i
  rw [Rec.concat,Rec.concat]
  split
  · have g := Zero.Cycle.undo equal history i (by assumption)
    rw [Repeat.unpacked] at g
    exact g
  rfl

theorem panel {a : Tile} {cs : List Cut}
    (e : parts u ((stack k).reverse++v) cs (rays a) (bits a)=true) :
    Trio.Panel u v (place a) (rays a) k := by
  refine ⟨?_,fun s => Rec.tail _ _ _,?_,?_⟩
  · intro s i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [stack,Twin.train,fill_append,←show stack i=Twin.train history [] i from rfl,ih]
      have g := Repeat.packed history (place a (fillTrace history (fillTrace (stack i) s)))
      rw [passive,Repeat.unpacked] at g
      exact g
  · intro x s n i h d
    rw [place] at d
    have g := (steadyTile a).periods (Stage.unpack d).1 i (by rw [At,train_size];exact h)
    rw [At,train_size] at g
    exact g
  intro x s n hn h d
  rw [place] at d
  obtain ⟨p,q⟩ := Live.split (parts_ok hn h (Stage.unpack d).1 e).future
  rw [At,stack,train_size] at p
  rw [stack,train_size] at q
  exact ⟨p,⟨q⟩⟩

structure Hop where
  extra : Nat
  cuts : List Cut
  result : Trace

def charge : List Hop → Nat
  | [] => 0
  | g::gs => g.extra + charge gs

def valid (v : Trace) : Trace → List Tile → List Hop → Bool
  | u,[],[] => u == v
  | u,a::ts,g::gs =>
      parts u ((stack g.extra).reverse++g.result) g.cuts (rays a) (bits a) &&
      valid v g.result ts gs
  | _,_,_ => false

theorem verify {ts : List Tile} {gs : List Hop} (e : valid v u ts gs=true) :
    Trio.Panel u v (tape ts) (span ts) (charge gs) := by
  induction ts generalizing u gs with
  | nil =>
    cases gs
    · rw [valid,beq_iff_eq] at e
      subst u
      exact Trio.Logic.idle v
    · contradiction
  | cons t ts ih =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      rw [valid,Bool.and_eq_true] at e
      exact (panel e.1).follow (ih e.2)

end Field.Pair.Prime
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
