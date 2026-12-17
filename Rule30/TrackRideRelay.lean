import Rule30.TrackRideField

/-! At the boundary between two ten-tick intervals, every one
of the 128 possible eastern seven-bit continuations gives the same
five meaningful transfers. These are single-cell comparisons on
the actual register. -/
namespace Rule30.TrackRide
open RightMemory (Ready)
open TrackBrake (iterate)
open Center.Reverse (short)
open Center (word_bit)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 300000

def opening (r : Nat) := 12 ||| (4521 <<< 4) ||| (r <<< 17)

variable {x : Row} {j : Int}

theorem register (h : Ready x j true) :
    ∃r : Fin 128, Field x (j-3) 0 24 (opening r.val) := by
  let u := Center.Reverse.word x (j+14) 7
  have v : Center.Reverse.word x (j+1) 13=4521 := (RightMemory.ready.mp h).2
  refine ⟨⟨u,short x (j+14) 7⟩,?_⟩
  intro i _ p
  rw [opening,Int.natCast_zero,Int.sub_zero,Nat.testBit_or,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
  by_cases a : i<4
  · rw [decide_eq_false (show ¬4≤i by omega),decide_eq_false (show ¬17≤i by omega),
      Bool.false_and,Bool.false_and,Bool.or_false,Bool.or_false,
      show j-3+↑i=j-↑(3-i:Nat) by omega,h.1]
    exact (show ∀i : Fin 4,RightMemory.col (3-i.val) 0=(12:Nat).testBit i.val by decide +kernel)
      ⟨i,a⟩
  rw [decide_eq_true (show 4≤i by omega),Bool.true_and,Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (show 12<2^4 by decide) (Nat.pow_le_pow_right (by decide) (by omega))),
      Bool.false_or]
  by_cases b : i<17
  · rw [decide_eq_false (show ¬17≤i by omega),Bool.false_and,Bool.or_false,←v,
      word_bit x (j+1) (show i-4<13 by omega)]
    exact congrArg x (by omega)
  rw [decide_eq_true (show 17≤i by omega),Bool.true_and,Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (show 4521<2^13 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega))),Bool.false_or]
  dsimp only [u]
  rw [word_bit x (j+14) (show i-17<7 by omega)]
  exact congrArg x (by omega)

private theorem table : ∀ r : Fin 128,
    let u := opening r.val
    let v := iterate u 5
    u.testBit 12=true ∧ u.testBit 9=true ∧ u.testBit 11=true ∧
    v.testBit 20=true ∧ v.testBit 13=true ∧
    (iterate (u ^^^ (1 <<< 12)) 5).testBit 20=false ∧
    (iterate (u ^^^ (1 <<< 9)) 5).testBit 13=false ∧
    (iterate (v ^^^ (1 <<< 20)) 5).testBit 22=false ∧
    (iterate (v ^^^ (1 <<< 13)) 5).testBit 23=false ∧
    (iterate (v ^^^ (1 <<< 13)) 5).testBit 20=false := by decide +kernel

def transfer (x : Row) (j : Int) : Prop :=
  let y := run x 5
  x (j+9)=true ∧ x (j+6)=true ∧ x (j+8)=true ∧
  y (j+12)=true ∧ y (j+5)=true ∧
  run (TrackGraft.flip x (j+9)) 5 (j+12)=false ∧
  run (TrackGraft.flip x (j+6)) 5 (j+5)=false ∧
  run (TrackGraft.flip y (j+12)) 5 (j+9)=false ∧
  run (TrackGraft.flip y (j+5)) 5 (j+10)=false ∧
  run (TrackGraft.flip y (j+5)) 5 (j+7)=false

theorem sustained (h : Ready x j true) : transfer x j := by
  obtain ⟨r,f⟩ := register h
  have g := f.advance 5
  have a := (f.edit 12 (j+9) (by omega)).advance 5
  have b := (f.edit 9 (j+6) (by omega)).advance 5
  have c := (g.edit 20 (j+12) (by omega)).advance 5
  have d := (g.edit 13 (j+5) (by omega)).advance 5
  unfold transfer
  dsimp only
  rw [f.at_site 12 (j+9) (by omega) (by decide) (by decide),
      f.at_site 9 (j+6) (by omega) (by decide) (by decide),
      f.at_site 11 (j+8) (by omega) (by decide) (by decide),
      g.at_site 20 (j+12) (by omega) (by decide) (by decide),
      g.at_site 13 (j+5) (by omega) (by decide) (by decide),
      a.at_site 20 (j+12) (by omega) (by decide) (by decide),
      b.at_site 13 (j+5) (by omega) (by decide) (by decide),
      c.at_site 22 (j+9) (by omega) (by decide) (by decide),
      d.at_site 23 (j+10) (by omega) (by decide) (by decide),
      d.at_site 20 (j+7) (by omega) (by decide) (by decide)]
  exact table r

theorem unlimited (h : Ready x j true) (n : Nat) :
    transfer (run x (10*n)) (j+n) := sustained (h.travel n)

end Rule30.TrackRide
