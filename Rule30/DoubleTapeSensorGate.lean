import Rule30.DoubleTapeSensorProbe

/-! A 46-tick predicate of a guarded command and the next 28 raw
cells. The 10-tick suffix restores the guard. The lower program
does not depend on any of these 29 input bits. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Sensor
open Ruler Routing.Op Two.Feedback.Five
open Rule30.Plan.Packed (pack pack_bit)
set_option Elab.async false

def code : Nat := 3239086350298287411
def header (q : Bool) := code ||| (2+q.toNat) <<< 63
def sense := Loop.load (header false) 46 63
def guard := Loop.load 13515 10 15
def gate (y : Row) := sense (guard y)
def predicate (b : Nat) := (evolve (code ||| (3 ||| (b <<< 2)) <<< 63) 46).testBit 0
def payload (x : Row) := pack (fun i => x (2+i)) 28
def keep (x : Row) := predicate (payload x)

variable {x y : Row} {k : Nat}

theorem low (i : Nat) (lt : i<63) : (header false).testBit i=code.testBit i := by
  rw [header,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_false (by omega),Bool.false_and,
    Bool.or_false]

theorem head (x : Row) (g : x 1=true) : Fits x 0 2 (2+(x 0).toNat) := by
  intro i hi
  rcases (show i=0 ∨ i=1 by omega) with e|e
  · subst i;simp;cases x 0 <;> decide
  subst i;simp [g];cases x 0 <;> decide

private theorem senses (q : Bool) : Test (header q) 65 (header false) 46 := by
  unfold Test
  decide +revert +kernel

private theorem off :
    1≤Quick.clear (header false) 65 46 ∧
      (evolve (header false) 46).testBit 0=false := by decide +kernel

theorem sense.act (a : LeftEq x (sense y)) (g : x 1=true) :
    LeftEq (Guarded.after x 46 63) y ∧ Guarded.after x 46 63 0=(x 0 && keep x) := by
  have f : Fits x (-63) 65 (header (x 0)) :=
    input a (by decide) (by decide) low (head x g)
  refine ⟨shield a f (senses _),?_⟩
  cases e : x 0 with
  | false =>
    rw [e] at f
    exact Quick.reveal f 46 0 off.1 |>.trans off.2
  | true =>
    have h := head x g
    rw [e] at h
    have u : Fits x (0+↑(2:Nat)) 28 (payload x) := by
      intro i hi
      rw [payload,pack_bit,decide_eq_true hi,Bool.true_and]
      rfl
    have r := input a (by decide) (by decide) low (h.join u (by decide))
    rw [Bool.true_and]
    exact read r 46 0 (by decide)

private def word (q : Bool) := 13515 ||| q.toNat <<< 15

private theorem restores (q : Bool) :
    Test (word q) 16 13515 10 ∧ 2≤Quick.clear (word q) 16 10 ∧
    (evolve (word q) 10).testBit 0=q ∧ (evolve (word q) 10).testBit 1=true := by
  unfold Test
  decide +revert +kernel

theorem guard.act (a : LeftEq x (guard y)) :
    Loop.Reached (Guarded.after x 10 15) y (x 0) := by
  have h : Fits x 0 1 (x 0).toNat := by
    intro i hi
    rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
    cases x 0 <;> decide
  have f : Fits x (-15) 16 (word (x 0)) :=
    input a (by decide) (by decide) (fun _ _ => rfl) h
  obtain ⟨s,l,b,g⟩ := restores (x 0)
  refine ⟨shield a f s,?_,?_⟩
  · exact (Quick.reveal f 10 0 (by omega)).trans b
  exact (Quick.reveal f 10 1 (by omega)).trans g

theorem gate.pins (p : Pins x k y) : Pins (gate x) (78+k) (gate y) := by
  rw [show 78+k=63+(15+k) by omega]
  exact Loop.load.pins _ _ _ (by decide) (Loop.load.pins _ _ _ (by decide) p)

theorem gate.go (a : LeftEq x (gate y)) (g : x 1=true) :
    Loop.Reached (Guarded.after x 56 78) y (x 0 && keep x) := by
  obtain ⟨l,b⟩ := sense.act a g
  have r := guard.act l
  rw [b,Guarded.after_after] at r
  exact r

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Sensor
