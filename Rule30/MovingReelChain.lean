import Rule30.MovingReelCarry

/-! A single western tape supplies the two new literal digits on
each visit. The first input of every subsequent gate is the
preceding Rule 110 answer computed on this orbit. -/
namespace Rule30.MovingReel
open Routing.Op (LeftEq Pins preserve readied)

abbrev Pairs := Nat → Bool × Bool

def build (p : Pairs) (k : Nat) : Nat → Row
  | 0 => fun _ => false
  | n+1 => (carry (p k).1 (p k).2).load (build p (k+1) n)

def deck (p : Pairs) (k : Nat) : Row := fun i =>
  if i<0 then build p k ((-i).toNat/8+1) i else false

def track (x : Row) (k : Nat) : Row := fun i => run x (5*k) (i-3*↑k)

def high (p : Pairs) (a b c : Bool) : Nat → Bool
  | 0 => a
  | 1 => rule a b c
  | k+2 => rule (high p a b c (k+1)) (p k).1 (p k).2

def Live (x : Row) (p : Pairs) (a b c : Bool) := LeftEq x (deck p 0) ∧ Holds x a b c

variable {x : Row} {a b c : Bool} {p : Pairs}

theorem build.stable (p : Pairs) (k n m : Nat) :
    Pins (build p k n) (8*min n m) (build p k m) := by
  induction n generalizing k m with
  | zero => intro i u v;omega
  | succ n ih =>
    cases m with
    | zero => intro i u v;omega
    | succ m =>
      rw [build,build,show 8*min (n+1) (m+1)=8+8*min n m by omega]
      exact preserve (carry.safe _ _) (ih (k+1) m)

theorem deck.load (p : Pairs) (k : Nat) :
    LeftEq (deck p k) ((carry (p k).1 (p k).2).load (deck p (k+1))) := by
  intro i l
  rw [deck,if_pos l,build]
  have z : Pins (build p (k+1) ((-i).toNat/8)) (8*((-i).toNat/8)) (deck p (k+1)) := by
    intro j u v
    rw [deck,if_pos v]
    exact build.stable p _ _ _ j (by omega) v
  exact preserve (carry.safe _ _) z i (by change -(↑(8+8*((-i).toNat/8)):Int)≤i;omega) l

theorem track.zero (x : Row) : track x 0=x := by funext i;simp [track,run]

theorem track.next (x : Row) (k : Nat) : track x (k+1)=after (track x k) := by
  funext i
  rw [track,after]
  unfold track
  rw [Recurrent.translate,←run_add]
  congr 1 <;> omega

theorem Live.later (h : Live x p a b c) (k : Nat) :
    let y := track x (k+1)
    LeftEq y (deck p (k+1)) ∧ Holds y (high p a b c (k+1)) (p k).1 (p k).2 := by
  induction k with
  | zero =>
    dsimp only
    rw [track.next,track.zero,high]
    exact (h.2.step (h.1.trans (deck.load p 0))).2
  | succ k ih =>
    obtain ⟨s,t⟩ := ih
    dsimp only
    rw [track.next,high]
    exact (t.step (s.trans (deck.load p (k+1)))).2

theorem Live.west (h : Live x p a b c) (k : Nat) : LeftEq (track x k) (deck p k) := by
  cases k with
  | zero => rw [track.zero];exact h.1
  | succ k => exact (h.later k).1

theorem Live.read (h : Live x p a b c) (k : Nat) :
    run x (5*k+4) (-3*↑k)=high p a b c (k+1) := by
  have q : run (track x k) 4 0=high p a b c (k+1) := by
    have g := (h.west k).trans (deck.load p k)
    cases k with
    | zero =>
      rw [track.zero] at g ⊢
      exact (h.2.step g).1
    | succ k => exact ((h.later k).2.step g).1
  unfold track at q
  rw [Recurrent.translate,←run_add,show 0-3*↑k= -3*↑k by omega] at q
  exact q

theorem Live.replaced (h : Live x p a b c) (u v w : Bool) :
    Live (assign x 0 u v w) p u v w := by
  have r := h.1.trans (deck.load p 0)
  constructor
  · intro i l
    rw [assign,if_neg (by omega),if_neg (by omega),if_neg (by omega),h.1 _ l]
  exact (Packet.Has.split (m:=3) ((h.2.raw (readied (carry.safe _ _) r).1).assigned u v w)).2

end Rule30.MovingReel
