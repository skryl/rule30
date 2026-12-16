import Rule30.CompassGrowthCounterRacePairTagNandVetoResult

/-!
One extra five-cell word is safe all the way to every ordinary
empty command. The new test uses a subset of the existing sites,
and needs no memory. Its role is to admit a second physical
encoding of the empty command after deleting a returning pair.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Nand
namespace Veto
open Cancel (meet)
open Queue.Flare (bit)
open Center.Reverse (word)

def alt (z : Row) := z 7=true ∧ z 8=false ∧ z 9=false ∧ z 10=true ∧ z 11=true

variable {n t s : Nat} {z : Row} {x y : Bool}

private theorem test_alt (s : Nat) (l : s<11) :
    ∀v : Fin 512,(Cancel.limit s).testBit v.val=true →
      ¬(v.val.testBit 1=true ∧ v.val.testBit 2=false ∧ v.val.testBit 3=false ∧
         v.val.testBit 4=true ∧ v.val.testBit 5=true) := by
  rcases show s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10
    by omega with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem held_alt (a : Cancel.Held z s) (l : s<11) : ¬alt z := by
  have f := test_alt s l ⟨word _ _ 9,Center.Reverse.short ..⟩ a.2
  dsimp only at f
  repeat' rw [Center.word_bit _ _ (by decide)] at f
  exact f

theorem seed_alt (n : Nat) (y : Bool) (l : t<tick n+11) :
    ¬alt (run (seed n (some y)) t) := by
  by_cases b : t≤meet n
  · have e (j : Int) (h : 7≤j) (u : j≤11) :
        run (seed n (some y)) t j=bit (12+39*↑(t%11)+j) := by
      rw [PairTag.earlier _ b h u,periodic]
      apply Queue.Flare.same;omega
    rw [alt,e 7 (by decide) (by decide),e 8 (by decide) (by decide),
      e 9 (by decide) (by decide),e 10 (by decide) (by decide),e 11 (by decide) (by decide)]
    exact (by unfold alt;decide +kernel :
      ∀i : Fin 11,¬alt (fun j => bit (12+39*↑i.val+j))) ⟨t%11,by omega⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge b)
  rw [run_add]
  cases y
  · rw [tick_eq] at l
    rw [alt]
    repeat' rw [packed (cold_packed n) (by omega) (by omega)]
    exact (by unfold alt base;decide +kernel :
      ∀i : Fin 17,¬alt (view (-12) base i.val)) ⟨j,by omega⟩
  rw [seed,if_pos rfl]
  exact held_alt (joined n j) (by omega)

theorem approach (h : t≤tick n) : ¬alt (run (field n x y) t) := by
  by_cases b : t+2≤tick n
  · rw [alt,untouched h (by omega),untouched h (by omega),untouched h (by omega),
      untouched h (by omega),untouched h (by omega)]
    exact seed_alt n y (by omega)
  have e : run (field n x y) t 9=true := by
    rw [untouched h (by omega)]
    rw [tick_eq] at b h
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show meet n≤t by omega)
    cases y
    · exact (late_window _ _ (by omega)).2.2 (by omega) (by omega)
    rw [seed,if_pos rfl,run_add]
    exact (held_safe (joined n i) (by omega)).2 (by omega) (by omega)
  exact fun a => Bool.false_ne_true (a.2.2.1.symm.trans e)

theorem rising (g : Gate z y) : ¬alt (step (pointIn z false)) := by
  have p := (g.pins false).2.2.1
  exact fun a => Bool.false_ne_true (a.2.2.1.symm.trans p)

theorem late (c : Cycle z) (l : t<13) : ¬alt (run (pointIn z false) t) := by
  by_cases b : t=0
  · rw [b,run]
    have e := ((gate_of c).visible false).2.2
    exact fun a => Bool.false_ne_true (a.2.2.1.symm.trans e)
  by_cases d : t=1
  · rw [d,run,run];exact rising (gate_of c)
  exact fun a => pair_safe c (by omega : 2≤t) (by omega) ⟨a.1,a.2.1⟩

end Veto

end Nand

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
