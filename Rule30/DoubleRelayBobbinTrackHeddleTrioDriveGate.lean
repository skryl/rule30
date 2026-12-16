import Rule30.DoubleRelayBobbinTrackHeddleTrioDriveDeck
import Rule30.DoubleRelayBobbinTrackHeddleSettleView

/-! At each command the same four physical cells supply the head, tail and selected appendant. On the final command the live site 3 writes a programmable digit and site 0 writes its high companion. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Trio
open Hold (Safe field width seed)
open Center.Reverse (word)
open CTS (Config Program)
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {x : Row} {b : Bool}

namespace Drive
open Settle (Stage reg)

def beginBit (x : Row) (n : Nat) := run x (11*n) 2
def liveBit (x : Row) (n : Nat) := run x (11*n+5) 3

/-- All three required queues and the data used in the final write. -/
structure Pins (y : Row) (d : Bool) : Prop where
  second : y 1=true
  a : run y 3 0=true
  b : run y 3 1=(!y 2)
  c : run y 3 2=true
  d0 : run y 5 0=true
  d1 : run y 5 1=(!y 2)
  d2 : run y 5 2=y 2
  write : y 2=false → run y 5 3=d
  later : run y 11 2=(y 2 || d)

structure Runs (d : Deck) (x : Row) : Prop where
  ready : Ready x
  pins : ∀n,Pins (run x (11*n)) (d.command n)

private theorem one (i : Nat) (h : On x i) (e : i=3 ∨ i=5) : x 0=true := by
  have z : ∀j : Fin 64, (mask 3).testBit j.val=true ∨ (mask 5).testBit j.val=true →
      j.val.testBit 0=true := by decide +kernel
  have w : (word x 0 6).testBit 0=true := z ⟨word x 0 6,Center.Reverse.short x 0 6⟩
    (by rcases e with rfl|rfl;exact Or.inl h.tape;exact Or.inr h.tape)
  rw [Center.word_bit _ _ (by decide)] at w
  exact w

theorem wires (r : Ready x) (d : Bool) (s : Stage)
    (p : ∀t, t<11 → run x t 2=(reg s).testBit t)
    (q : run x 11 2=(reg s).testBit 11)
    (a : (reg s).testBit 11=(x 2 || d)) : Pins x d := by
  have e : x 2=(reg s).testBit 0 := p 0 (by decide)
  have b : run x 3 1= !run x 2 2 := r.tick 2
  have c : run x 5 1= !run x 4 2 := r.tick 4
  have f : run x 6 2= !(run x 5 1 && run x 5 3) := r.tick 5
  have g : run x 5 1=(!x 2) := by
    rw [c,p 4 (by decide),e];cases s <;> rfl
  refine ⟨r.2.2.2,one 3 (r.always 3) (Or.inl rfl),?_,?_,
    one 5 (r.always 5) (Or.inr rfl),g,?_,?_,q.trans a⟩
  · rw [b,p _ (by decide),e];cases s <;> rfl
  · rw [p _ (by decide)];cases s <;> rfl
  · rw [p _ (by decide),e];cases s <;> rfl
  intro l
  rw [l,Bool.false_or] at a
  rw [p _ (by decide),g,l] at f
  rw [←a]
  rw [l] at e
  have eq : (reg s).testBit 6=(!(reg s).testBit 11) := by
    cases s <;> first | rfl | contradiction
  rw [eq] at f
  simpa using congrArg (!·) f.symm

end Drive

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Trio
