import Rule30.CompassGrowthCounterRacePairTagNandVetoBell

/-!
The same detector that recognizes every ordinary empty command
also recognizes a canceled pair at the next command, two ticks
after the late NAND changes. No phase or launch date is supplied
to any of its tests.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Nand
namespace Veto
open Guard (splice)
open Center.Reverse (word)
open Queue.Flare (Band Valid)

variable {z : Row}

private theorem before (z : Row) (a : z 8=true ∨ z 7=false) : Safe z ∧ ¬alt z := by
  rcases a with a|a <;> simp [Safe,warn,endNow,alt,a]

theorem exit (a : Cancel.Held z 7) (h : word z 6 8≠219) :
    let q := pointIn z true
    (Safe q ∧ ¬alt q) ∧ (Safe (step q) ∧ ¬alt (step q)) ∧
      (endNow (run q 2) ∨ alt (run q 2)) := by
  have u := begins a h
  have v : Band (step (pointIn z true)) 6 (Cancel.color 8) 8 secondMask :=
    u.next (by decide +kernel : Valid (Cancel.color 7) false 8 firstMask secondMask)
  have w : Band (run (pointIn z true) 2) 6 (Cancel.color 9) 8 thirdMask :=
    v.next (by decide +kernel : Valid (Cancel.color 8) false 8 secondMask thirdMask)
  refine ⟨before _ (.inl (release a h).high),before _ (.inr ?_),?_⟩
  · have f := (by decide +kernel :
        ∀i : Fin 256,secondMask.testBit i.val=true → i.val.testBit 1=false)
      ⟨word _ _ 8,Center.Reverse.short ..⟩ v.2
    dsimp only at f
    rw [Center.word_bit _ _ (by decide)] at f
    exact f
  have f := (by decide +kernel : ∀i : Fin 256,thirdMask.testBit i.val=true →
      (i.val.testBit 0=false ∧ i.val.testBit 1=true ∧ i.val.testBit 2=false ∧
       i.val.testBit 3=false ∧ i.val.testBit 4=false ∧ i.val.testBit 5=false) ∨
      (i.val.testBit 1=true ∧ i.val.testBit 2=false ∧ i.val.testBit 3=false ∧
       i.val.testBit 4=true ∧ i.val.testBit 5=true))
    ⟨word _ _ 8,Center.Reverse.short ..⟩ w.2
  dsimp only at f
  repeat' rw [Center.word_bit _ _ (by decide)] at f
  exact f

theorem canceled (n : Nat) : hit (finishAt n) (tick n+11) := by
  have e := exit (show Cancel.Held (run (panel n true) 9) 7 from (initial n true).live rfl 9)
    (good_front n)
  constructor
  · have g : endNow (finishAt n (tick n+11)) ∨ alt (finishAt n (tick n+11)) := by
      rw [finishAt,show tick n+11=tick n+9+2 by omega,spliced]
      exact e.2.2
    exact g.elim (fun a => .inl (.inr (.inr a))) Or.inr
  have q (i : Nat) (l : i<tick n+11) : Safe (finishAt n i) ∧ ¬alt (finishAt n i) := by
    by_cases b : i<tick n+9
    · rw [finishAt,splice,if_pos b]
      exact ⟨by rw [original,encoded];exact Nand.original n true l,
        fun v => (plain n).2.2.2 i (.inr v)⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt b)
    rw [finishAt,spliced]
    rcases show j=0 ∨ j=1 by omega with rfl|rfl
    · rw [run];exact e.1
    rw [run,run];exact e.2.1
  rintro t l ((v|⟨i,rfl,v⟩|v)|v)
  · exact (off n).2.1.2 _ (by omega) v
  · exact (q i (by omega)).1.1 v
  · exact (q _ l).1.2 v
  exact (q _ l).2 v

theorem contrast (n j : Nat) :
    let a := continueAt n .returnNand
    let b := finishAt n
    let u := tick n+11+11*j
    (∀t,¬ring a t) ∧ Feed (a u) ∧ Drop (a u) ∧ hit (flip a u) (u+13) ∧
    aWord (b (tick n+11))=[] ∧ hit b (tick n+11) ∧
    firstColumn b (tick n+24) ∧ firstSpatial b (tick n+28) := by
  obtain ⟨x,y,z,w⟩ := after_latch n .returnNand j
  exact ⟨x,y,z,w,(off n).1,canceled n,(off n).2⟩

end Veto

end Nand

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
