import Rule30.Period20MemoryBeacon

/-! A reusable reduction of every finite western computation to the same east-driven update. The initial row outside the window to the west is arbitrary. -/
namespace Rule30.Period20.Memory
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

def Covers (x : Row) (k d w : Nat) := Block.atSite ⟨d+width k,w⟩ x (18-↑d)
def Payload (x : Row) (d v : Nat) := Block.atSite ⟨d,v⟩ x (18-↑d)

variable {x : Row} {k d v w t : Nat} {long b go : Bool}

theorem Fits.prepend (h : Fits x k w) (p : Payload x d v) :
    Covers x k d (2^d*w+v%2^d) := by
  intro i g
  change i<d+width k at g
  dsimp only
  rw [Nat.testBit_two_pow_mul_add _ (Nat.mod_lt v (Nat.pow_pos (by decide)))]
  split
  next l =>
    rw [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
    exact p i l
  next l =>
    rw [show (18:Int)-↑d+↑i=18+↑(i-d) by omega]
    exact h (i-d) (show i-d<width k by omega)

theorem Covers.boundary (h : Covers x k d w) (g : Wind x k t) :
    Block.atSite ⟨d+width k+2,extend (d+width k) t w⟩ x (18-↑d) := by
  intro i hi
  change i<d+width k+2 at hi
  dsimp only [extend]
  rw [Nat.testBit_two_pow_mul_add _ (Nat.mod_lt w (Nat.pow_pos (by decide)))]
  split
  next l =>
    rw [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
    exact h i l
  next l =>
    rw [g _ (by unfold pos;unfold width at *;omega)]
    have e := feed (k:=k) (t:=t) (i-(d+width k)) (by omega)
    rwa [show 18+↑(width k+(i-(d+width k)))=(18:Int)-↑d+↑i by omega] at e

theorem Covers.next (h : Covers x k d w) (g : Wind x k t) :
    Covers (frame x 1) k d (nextWord (extend (d+width k) t w)%2^(d+width k)) := by
  intro i hi
  change i<d+width k at hi
  have q := h.boundary g
  dsimp only
  rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,bitStep,evolve x 0,
    Ruler.origin,q i (show i<d+width k+2 by omega),
    show 18-↑d+↑i+1=(18:Int)-↑d+↑(i+1:Nat) by omega,
    q (i+1) (show i+1<d+width k+2 by omega),
    show 18-↑d+↑i+2=(18:Int)-↑d+↑(i+2:Nat) by omega,
    q (i+2) (show i+2<d+width k+2 by omega)]

theorem Loaded.cover (h : Loaded x b go k) (q : Covers x k d w) (u : Nat) :
    Covers (frame x u) k d (Memory.sweep (d+width k) w u) := by
  induction u with
  | zero => rw [Ruler.origin];exact q
  | succ u ih =>
    rw [Ruler.add,Memory.sweep]
    exact ih.next (h.wind u)

def westStep (long b go y : Bool) (d v : Nat) :=
  sweep (d+width long.toNat) (2^d*loadedWord long b go y+v%2^d) (spacing long)%2^d

theorem Loaded.write (h : Loaded x b go long.toNat) (p : Payload x d v) :
    Payload (frame x (spacing long)) d (westStep long b go (x 18) d v) := by
  have u := h.cover (h.pack.prepend p) (spacing long)
  intro i hi
  change i<d at hi
  dsimp only [westStep]
  rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  exact u i (show i<d+width long.toNat by omega)

/-- A single initial window supplies every later input to the same finite history. -/
def history (long b go y : Bool) (d v : Nat) : Nat → Nat
  | 0 => v
  | n+1 => westStep long (storeAt long b go n) go (targetAt long b go y n)
      d (history long b go y d v n)

theorem Loaded.history (h : Loaded x b go long.toNat) (p : Payload x d v) (n : Nat) :
    Payload (frame x (visit long n)) d (Memory.history long b go (x 18) d v n) := by
  induction n with
  | zero => rw [visit,Nat.zero_mul,Ruler.origin];exact p
  | succ n ih =>
    have u := (h.visits n).1.write ih
    rw [(h.visits n).2] at u
    rw [visit,Nat.succ_mul,←visit,Ruler.add,Memory.history]
    exact u

end Rule30.Period20.Memory
