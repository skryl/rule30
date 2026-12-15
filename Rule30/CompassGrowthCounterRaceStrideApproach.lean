import Rule30.CompassGrowthCounterRaceStrideResult

/-!
Sharpen the first sixteen phases of the incoming Y front.
The broad flight envelope alone allows a spurious observation
at site 7 one tick too early. Starting at phase 18 removes it.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride
open Queue.Flare (Valid Band back)
open Center.Reverse (word)

private def trim : Nat → Nat
  | 0 => 0x88808880
  | 1 => 0x2020202
  | 2 => 0x10100010
  | 3 => 0x40404040
  | 4 => 0x800080
  | 5 => 0x1010100
  | 6 => 0x2020000
  | 7 => 0x8008000
  | 8 => 0x10001
  | 9 => 0x1010001
  | 10 => 0x2020002
  | 11 => 0x4044004
  | 12 => 0x40404040
  | 13 => 0x4040404
  | 14 => 0x10101000
  | _ => 0x800080

private def center (n : Nat) : Int := 13-↑(n/2)
private def angle (n : Nat) := Queue.Flare.phase (18+n)

private theorem valid (n : Nat) (h : n<15) :
    Valid (angle n) (decide (n%2=1)) 5 (trim n) (trim (n+1)) := by
  have d : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨
      n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14 := by omega
  rcases d with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem approach (y : Nat) {n : Nat} (h : n≤15) :
    Band (run (upper (3*y)) (858*y+n)) (center n) (angle n) 5 (trim n) := by
  induction n with
  | zero =>
    have g := (incoming (3*y)).run (858*y)
    unfold Queue.Flare.Wave at g
    rw [show (18+858*y)%26=18 by omega,show Queue.Flare.center
      (Queue.Flare.site (11*(3*y)+1)) (18+858*y)=center 0 by
        unfold Queue.Flare.center Queue.Flare.site center;omega] at g
    apply g.phase
    unfold angle Queue.Flare.phase
    omega
  | succ n ih =>
    have g := (ih (by omega)).next (valid _ h)
    rw [show center n-back (decide (n%2=1))=center (n+1) by
      unfold center back;split <;> simp_all only [decide_eq_true_eq] <;> omega] at g
    apply g.phase
    unfold angle Queue.Flare.phase back
    split <;> simp_all only [decide_eq_true_eq] <;> omega

theorem readings (y : Nat) :
    run (upper (3*y)) (858*y+12) 7=false ∧
    run (upper (3*y)) (858*y+13) 7=false ∧
    run (upper (3*y)) (858*y+15) 7=true := by
  have a := (by decide +kernel : ∀ i : Fin 32,(trim 12).testBit i.val=true → i.val.testBit 0=false)
    ⟨word _ _ 5,Center.Reverse.short ..⟩ (approach y (n:=12) (by decide)).2
  have b := (by decide +kernel : ∀ i : Fin 32,(trim 13).testBit i.val=true → i.val.testBit 0=false)
    ⟨word _ _ 5,Center.Reverse.short ..⟩ (approach y (n:=13) (by decide)).2
  have c := (by decide +kernel : ∀ i : Fin 32,(trim 15).testBit i.val=true → i.val.testBit 1=true)
    ⟨word _ _ 5,Center.Reverse.short ..⟩ (approach y (n:=15) (by decide)).2
  dsimp only at a b c
  rw [Center.word_bit _ _ (by decide)] at a b c
  exact ⟨a,b,c⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride
