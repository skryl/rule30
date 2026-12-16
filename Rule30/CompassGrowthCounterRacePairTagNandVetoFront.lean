import Rule30.CompassGrowthCounterRacePairTagNandVetoWire
import Rule30.CompassGrowthCounterRacePairTagNandVetoPack

/-!
The hot input has a stronger property at the last possible veto.
Before the following pair arrives its eight lower sites cannot be
the exceptional word 219. All nine unknown high cells in that
cone are free.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Nand
namespace Veto
open Center.Reverse (word)
open Cancel (meet)

def block (w e : Nat) := 0x8dade+2^21*(w+2^8*e)

private theorem table (w : Fin 256) (h : (mask 3).testBit w.val=true) :
    ∀e : Fin 512,(Four.sweep 1 (block w.val e.val) 15)%2^8≠219 := by
  have q := (by decide +kernel : ∀k : Fin 256,(mask 3).testBit k.val=true →
    k.val=38 ∨ k.val=62 ∨ k.val=86 ∨ k.val=166 ∨ k.val=214 ∨ k.val=230) w h
  rcases q with p|p|p|p|p|p <;> rw [p] <;> decide +kernel

private theorem low (n : Nat) :
    word (run (switched n) (meet n)) (-9) 21=0x8dade := by
  have g : word (run (switched n) (meet n)) (-9) 21=
      word (Cancel.port true false) (-9) 21 := by
    apply Center.words_equal
    intro i h
    rw [low_wire (Nat.le_refl _) (by omega)]
    have e := Cancel.untouched (Nat.le_refl n) (Nat.lt_succ_self n)
    rw [decide_eq_true rfl] at e
    exact e _ (by omega) (by omega)
  rw [g];decide +kernel

private theorem late {z : Row} {v : Nat} (h : word z (-9) 38=v) :
    word (run z 15) 6 8=(Four.sweep 1 v 15)%2^8 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow]
  by_cases u : j<8
  · rw [decide_eq_true u,Bool.true_and,Center.word_bit _ _ u,
      packed h (by omega) (by omega),view]
    exact congrArg (Nat.testBit (Four.sweep 1 v 15)) (by omega)
  rw [←Nat.mod_eq_of_lt (Center.Reverse.short (run z 15) 6 8),Nat.testBit_mod_two_pow]
  simp [u]

theorem good_front (n : Nat) : word (run (panel n true) 9) 6 8≠219 := by
  let z := run (switched n) (meet n)
  have h : word z (-9) 38=block (word z 12 8) (word z 20 9) := by
    rw [show 38=21+(8+9) by decide,cat,cat _ _ 8 9,show (-9:Int)+↑(21:Nat)=12 by decide,
      show (12:Int)+↑(8:Nat)=20 by decide]
    have q : word z (-9) 21=0x8dade := low n
    rw [q];rfl
  have p : run (panel n true) 9=run z 15 := by
    rw [panel,tick_eq,seed,if_pos rfl,run_add]
    exact (run_add z 6 9).symm
  rw [p,late h]
  exact table ⟨word z 12 8,Center.Reverse.short ..⟩ (entrance n)
    ⟨word z 20 9,Center.Reverse.short ..⟩

theorem first_pins (n : Nat) : panel n true 10=false ∧ panel n true 11=true := by
  let z := run (switched n) (meet n)
  have h : word z (-9) 29=block (word z 12 8) 0 := by
    rw [show 29=21+8 by decide,cat,show (-9:Int)+↑(21:Nat)=12 by decide]
    have q : word z (-9) 21=0x8dade := low n
    rw [q,block,Nat.mul_zero,Nat.add_zero]
  have p : panel n true=run z 6 := by rw [panel,tick_eq,seed,if_pos rfl,run_add]
  rw [p,packed h (by decide) (by decide),packed h (by decide) (by decide)]
  exact (by decide +kernel : ∀v : Fin 256,(mask 3).testBit v.val=true →
    view (-9) (block v.val 0) 6 10=false ∧ view (-9) (block v.val 0) 6 11=true)
    ⟨word z 12 8,Center.Reverse.short ..⟩ (entrance n)

end Veto

end Nand

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
