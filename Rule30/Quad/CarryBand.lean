import Rule30.Quad.CarryFlow

/-!
A comparison can preserve one differing result indefinitely. Once
per round, restore only ordinary values in one short strip. The earlier
and later reads themselves, site 1 and the left controller are untouched.
-/
namespace Rule30.Quad.Carry
open Compact (AtRead processor)
open Station (Ready)
open Parity.Choice (toggle toggled)
open Center.Cycle (Member mask)
open Motion (Left)
open Fresh (assign)

variable {x y : Row} {b : Bool} {n : Nat}

def below (x y : Row) (n : Nat) := ∀ j≤(n:Int), x j=y j

private theorem left {v : Motion.Tape} (e : below y x n) (h : Left x 0 v) : Left y 0 v := by
  intro i
  rw [e _ (by omega)]
  exact h i

private theorem member {v : Nat} (e : below y x n) (h : Member x 0 n v) : Member y 0 n v := by
  have a : Center.Reverse.word y (0+1) n=Center.Reverse.word x (0+1) n := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases lt : i<n
    · rw [Center.word_bit _ _ lt,Center.word_bit _ _ lt,e _ (by omega)]
    have p := Nat.pow_le_pow_right (show 0<2 by decide) (show n≤i by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short _ _ _) p),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short _ _ _) p)]
  rw [Member,a]
  exact h

theorem upper (h : Ready x processor true) (e : below y (toggle (run x 3) 3) 17) :
    AtRead (run y 32) ∧ run y 32 1=true := by
  have w := h.left
  rw [←Station.fixed] at w
  have z : Left x 0 (Motion.code (Motion.code (Motion.code output end31) middle) begin3) := w
  have p : Left (run x 3) 0 (Motion.code (Motion.code output end31) middle) ∧
      Member (run x 3) 0 17 (Parity.Choice.perm 17 2 (Motion.scan 17 (write 17) middle)) :=
    z.execute (by decide : 0<17) (Motion.restrict (wide h) dispatch)
  have u : Left (toggle (run x 3) 3) 0 (Motion.code (Motion.code output end31) middle) := by
    intro j
    rw [toggle,assign,if_neg (by omega)]
    exact p.1 j
  have a := toggled (by decide : 2<17) p.2
  rw [show (1:Int)+↑(2:Nat)=3 by decide] at a
  have m : Left (run y 1) 0 (Motion.code output end31) ∧ Member (run y 1) 0 17 (write 17) :=
    (left e u).execute (by decide : 0<17) (member e a)
  have q := m.2
  rw [Member,write,Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true] at q
  have g : Member (run y 1) 0 17 (accept 17 true) := q.1.2
  have r := accepts m.1 g (by decide)
  rw [←run_add,show 1+31=32 by decide] at r
  exact r

theorem lower (h : Ready x processor b) (hit : run x 35 1=true)
    (e : below y (toggle (run x 4) 1) 13) : AtRead (run y 31) ∧ run y 31 1=false := by
  have w := h.left
  rw [←Station.fixed] at w
  have z : Left x 0 (Motion.code (Motion.code output end31) begin4) := w
  have p : Left (run x 4) 0 (Motion.code output end31) ∧
      Member (run x 4) 0 13 (suppress 13) :=
    z.execute (by decide : 0<13) (Motion.restrict h.data (positive b))
  rcases Parity.Choice.either p.2 with u|u
  · have q := (accepts p.1 u (by decide)).2
    rw [←run_add,show 4+31=35 by decide,hit] at q
    exact (Bool.false_ne_true q.symm).elim
  have a := toggled (by decide : 0<13) u
  rw [show (1:Int)+↑(0:Nat)=1 by decide] at a
  have v : Left (toggle (run x 4) 1) 0 (Motion.code output end31) := by
    intro j
    rw [toggle,assign,if_neg (by omega)]
    exact p.1 j
  exact accepts (left e v) (member e a) (by decide)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem zero (b : Bool) :
    ReturnMemory.outgoing b &&& Motion.scan 13 (Center.Masks.zeroes 13 0) begin3 =
      ReturnMemory.outgoing b := by decide +revert +kernel

theorem shared (h : Ready x processor b) :
    Left (run x 3) 0 (Motion.code (Motion.code output end31) middle) ∧
    run x 3 1=false ∧ Left (run x 4) 0 (Motion.code output end31) := by
  have w := h.left
  rw [←Station.fixed] at w
  have z : Left x 0 (Motion.code (Motion.code (Motion.code output end31) middle) begin3) := w
  have g : Member (run x 3) 0 13 (Center.Masks.zeroes 13 0) :=
    (z.execute (by decide : 0<13) (Motion.restrict h.data (zero b))).2
  have e : (Center.Reverse.word (run x 3) (0+1) 13).testBit 0=run x 3 1 := by
    simpa using Center.word_bit (run x 3) (0+1) (show 0<13 by decide)
  rw [Member,Center.Masks.zeroes_bit (by decide) (Center.Reverse.short _ _ _),e] at g
  have p : Left x 0 (Motion.code (Motion.code output end31) begin4) := w
  exact ⟨(early h).1,by simpa using g,
    (p.execute (by decide : 0<13) (Motion.restrict h.data (positive b))).1⟩

end Rule30.Quad.Carry
