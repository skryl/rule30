import Rule30.CompassGrowthCounterRacePairTagEmpty

/-!
On the earlier terminating tape the first empty word is 11100.
The last three propagation steps narrow the incoming mask to three
possible words, all agreeing on the three required bits.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
open Cancel (meet)
open Queue.Flare (bit Band Valid)
open Center.Reverse (word short)

private theorem near (n : Nat) :
    Band (run (upper (n+1)) (tap n 0)) 8 124 5 0x2020002 := by
  have g := (incoming (n+1)).run (Cancel.base n+7)
  unfold Queue.Flare.Wave at g
  rw [show (18+(Cancel.base n+7))%26=25 by unfold Cancel.base;omega,
    show Queue.Flare.center (Queue.Flare.site (11*(n+1)+1)) (18+(Cancel.base n+7))=10 by
      unfold Queue.Flare.center Queue.Flare.site Cancel.base;omega] at g
  have p : Band (run (upper (n+1)) (Cancel.base n+7)) 10 (Queue.Flare.phase 25) 5
      (Queue.Flare.flight 25) := g.phase (by unfold Queue.Flare.phase Cancel.base;omega)
  have a := p.next (by decide +kernel : Valid (Queue.Flare.phase 25) true 5
    (Queue.Flare.flight 25) 0x10001)
  have b := a.next (by decide +kernel : Valid (Queue.Flare.phase 25+39-1) false 5
    0x10001 0x1010001)
  have c := b.next (by decide +kernel : Valid (Queue.Flare.phase 25+39-1+39) true 5
    0x1010001 0x2020002)
  rw [show tap n 0=Cancel.base n+7+1+1+1 by unfold tap meet;omega,run,run,run]
  exact c.phase (by decide)

theorem short_mark (n : Nat) : word (run (board n none) (tap n 0)) 6 5=7 := by
  let z := run (upper (n+1)) (tap n 0)
  have a := near n
  have p : ∀w : Fin 32,(0x2020002 : Nat).testBit w.val=true →
      w.val.testBit 0=true ∧ w.val.testBit 1=false ∧ w.val.testBit 2=false := by decide +kernel
  have f := p ⟨word z 8 5,short ..⟩ a.2
  dsimp only at f
  rw [Center.word_bit _ _ (by decide),Center.word_bit _ _ (by decide),
    Center.word_bit _ _ (by decide)] at f
  have u : word (run (board n none) (tap n 0)) 6 5=word z 6 5 := by
    apply Center.words_equal
    intro j h
    exact Cancel.ahead (n+1) n _ (by unfold Cancel.right tap meet Cancel.base;omega)
  have w : word z 6 5=(z 6).toNat + 2*((z 7).toNat + 2*((z 8).toNat +
      2*((z 9).toNat+2*((z 10).toNat+2*0)))) := rfl
  rw [u,w,show z 6=true from (a.1 6 (by decide)).trans (by decide),
    show z 7=true from (a.1 7 (by decide)).trans (by decide),show z 8=true from f.1,
    show z 9=false from f.2.1,show z 10=false from f.2.2]
  decide

private theorem quiet_cases (i : Fin 7) (w : Fin 32)
    (a : w.val.testBit 0=bit (135+39*↑i.val))
    (b : w.val.testBit 1=bit (136+39*↑i.val))
    (c : w.val.testBit 2=bit (137+39*↑i.val))
    (d : i.val=4 → w.val.testBit 3=true) : w.val≠7 ∧ w.val≠28 := by
  decide +revert +kernel

private theorem prior (n i : Nat) (l : i<7) : ¬vacant (run (board n none) (meet n+i)) := by
  let z := run (board n none) (meet n+i)
  have u (j : Nat) (p : j≤2 ∨ j=3 ∧ i=4) :
      (word z 6 5).testBit j=bit (135+↑j+39*↑i) := by
    rw [Center.word_bit _ _ (by omega)]
    dsimp only [z]
    rw [ahead (by simp only [west,Cancel.right,meet,Cancel.base];omega)
        (by simp only [east,head,meet,Cancel.base];omega),periodic]
    apply Queue.Flare.same
    unfold meet Cancel.base
    omega
  have a := u 0 (.inl (by decide))
  have b := u 1 (.inl (by decide))
  have c := u 2 (.inl (by decide))
  have d : i=4 → (word z 6 5).testBit 3=true := by
    intro e
    rw [u 3 (.inr ⟨rfl,e⟩),e]
    decide
  have f := quiet_cases ⟨i,l⟩ ⟨word z 6 5,short ..⟩ a b c d
  exact fun h => h.elim f.1 f.2

theorem short_exact (n : Nat) : emptyAt (board n none) (tap n 0) := by
  refine ⟨.inl (short_mark n),?_⟩
  intro t e
  by_cases l : t<meet n
  · exact open_side _ l
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  exact prior n i (by unfold tap at e;omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
