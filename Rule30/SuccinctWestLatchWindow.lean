import Rule30.SuccinctWestLatch

/-! To replay r complete latch visits, no suffix beyond the initial
180-bit field is needed for the first two visits. Each extra visit
requires at most 112 further input bits. The state outside this
prefix is still present in the full evolving row. -/
namespace Rule30.Succinct.West.Latch
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated
open WestEight.Command
set_option Elab.async false
set_option maxHeartbeats 2200000
attribute [local irreducible] Rule30.run

variable (u v d e : Bool) (w : Word)

theorem localRun (n t : Nat) (p : Int) (l : p+↑t<180+↑n) :
    run (row (input u v d e (w.clipped n))) t p=run (row (input u v d e w)) t p := by
  apply light_cone
  intro i _ a
  unfold row system between
  split
  · rfl
  by_cases b : i.toNat<180
  · simp only [input,Word.bit,Word.lookup,Word.width,List.length_ofFn,if_pos b]
  simp only [input,Word.bit,Word.lookup,Word.width,List.length_ofFn,if_neg b]
  exact w.prefix_bit (by omega)

def Agree (x y : Row) (k : Nat) :=
  let t := 16+128*k
  let p : Int := 1-16*↑k
  run x t p=run y t p ∧
  (∀j : Int,-9≤j → j≤2 → run x (t+48) (p+j)=run y (t+48) (p+j)) ∧
  run x (t+64) (p-6)=run y (t+64) (p-6) ∧
  run x (t+128) (p-16)=run y (t+128) (p-16)

theorem replay (r k : Nat) (h : k<r) :
    Agree (row (input u v d e (w.clipped (112*(r-2))))) (row (input u v d e w)) k := by
  let n := 112*(r-2)
  let x := row (input u v d e (w.clipped n))
  let y := row (input u v d e w)
  let t := 16+128*k
  let p : Int := 1-16*↑k
  have a : run x t p=run y t p := localRun u v d e w n t p (by unfold t p n;omega)
  have b (j : Int) (f : -9≤j) (g : j≤2) :
      run x (t+48) (p+j)=run y (t+48) (p+j) :=
    localRun u v d e w n _ _ (by unfold t p n;omega)
  have q : Step x k := recurrence u v d e _ k
  have z : Step y k := recurrence u v d e _ k
  have c : run x (t+64) (p-6)=run y (t+64) (p-6) := by
    rw [q.2.1,z.2.1,a,show p-1=p+(-1) by omega,b (-1) (by decide) (by decide),
      b 2 (by decide) (by decide)]
  exact ⟨a,b,c,q.2.2.trans (c.trans z.2.2.symm)⟩

theorem retained {s : Word} (t : Nat)
    (h : ∀i : Nat,run (row (input u v d e w.marked)) (8*t) (0-↑t+↑i)=
       run (row (input u v d e s.marked)) (8*t) (0-↑t+↑i)) :
    w.expand=s.expand := by
  simp only [install,Logic.Trio.Latch.Wire.row,Logic.Trio.Latch.pre] at h
  have a := (Loop.recover _ _ _ _ _ _ t h).2
  apply Word.marked_injective
  apply Nat.eq_of_testBit_eq
  intro i
  have p := congrArg (fun y : Nat => y.testBit (180+i)) a
  dsimp only at p
  rw [Logic.Trio.Latch.Wire.input,Logic.Trio.Latch.Wire.input,
    Logic.suffix _ _ _ _ (by omega),Logic.suffix _ _ _ _ (by omega),
    Nat.add_sub_cancel_left] at p
  exact p

end Rule30.Succinct.West.Latch
