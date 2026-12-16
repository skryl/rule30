import Rule30.CompassGrowthCounterRacePairTagNandResult

/-!
Raising site 8 late in a returned pair removes that pair before
its command boundary. The proof needs one eight-bit exception
excluded at the edit. The incoming wire theorem supplies this
exclusion at the first pass for every input size.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Nand
namespace Veto
open Queue.Flare (bit Base Band Valid)
open Center.Reverse (word crop tail)
open Center (word_bit)

def firstMask := 2^31+2^47+2^111+2^127+2^159+2^175+2^239+2^255
def secondMask := 2^1+2^33+2^97+2^129+2^161+2^225
def thirdMask := 2^2+2^50+2^114+2^130+2^178+2^194+2^242
def fourthMask := 2^7+2^31+2^95+2^103+2^135+2^159+2^199+2^223

variable {z : Row}

theorem raw (a : Cancel.Held z 7) : z 8=false := by
  have f := (by decide +kernel : ∀i : Fin 512,(Cancel.limit 7).testBit i.val=true →
      i.val.testBit 2=false)
    ⟨word _ _ 9,Center.Reverse.short ..⟩ a.2
  dsimp only at f
  rw [word_bit _ _ (by decide)] at f
  exact f

theorem begins (a : Cancel.Held z 7) (h : word z 6 8≠219) :
    Band (pointIn z true) 6 (Cancel.color 7) 8 firstMask := by
  constructor
  · intro i e
    rw [pointIn,Growth.replace,if_neg (by omega),a.1 _ e]
  have f : word (pointIn z true) 6 8=word z 6 8+4 := by
    have g : word (pointIn z true) 9 5=word z 9 5 := by
      apply Center.words_equal
      intro i _
      rw [pointIn,Growth.replace,if_neg (by omega)]
    have p : pointIn z true 6=z 6 := by rw [pointIn,Growth.replace,if_neg (by decide)]
    have q : pointIn z true 7=z 7 := by rw [pointIn,Growth.replace,if_neg (by decide)]
    change (pointIn z true 6).toNat+2*((pointIn z true 7).toNat+
      2*((pointIn z true 8).toNat+2*word (pointIn z true) 9 5))=
      (z 6).toNat+2*((z 7).toNat+2*((z 8).toNat+2*word z 9 5))+4
    rw [g,p,q,raw a,show pointIn z true 8=true by rw [pointIn,Growth.replace,if_pos rfl]]
    simp;omega
  rw [f,←crop z 6 8]
  have g := (by decide +kernel : ∀i : Fin 512,(Cancel.limit 7).testBit i.val=true →
      i.val%2^8≠219 → firstMask.testBit (i.val%2^8+4)=true)
    ⟨word _ _ 9,Center.Reverse.short ..⟩ a.2
  exact g (by dsimp only;rw [crop];exact h)

private theorem incoming (q : Band z 6 (Cancel.color 10) 8 fourthMask) : Incoming z := by
  have f := (by decide +kernel : ∀v : Fin 256,fourthMask.testBit v.val=true →
    v.val.testBit 0=true ∧ v.val.testBit 1=true ∧
    (Queue.Flare.flight 2).testBit (v.val/2/2%2^5)=true)
    ⟨word _ _ 8,Center.Reverse.short ..⟩ q.2
  dsimp only at f
  rw [word_bit _ _ (by decide),word_bit _ _ (by decide),Center.Reverse.tail _ _ 7,Center.Reverse.tail _ _ 6,crop _ _ 5] at f
  refine ⟨?_,f.2.2⟩
  intro i l
  change i<8 at l
  by_cases e : i<6
  · rw [q.1 _ e]
    apply Queue.Flare.same
    unfold Queue.Flare.phase Queue.Flare.center Queue.Flare.site Cancel.color
    omega
  rcases show i=6 ∨ i=7 by omega with rfl|rfl
  · exact f.1.trans (by decide)
  exact f.2.1.trans (by decide)

structure Release (z : Row) : Prop where
  low : z 8=false
  high : pointIn z true 8=true
  only : ∀i,i≠8 → pointIn z true i=z i
  gone : aWord (run (pointIn z true) 2)=[]
  pulse : Incoming (run (pointIn z true) 3)
  later : Queue.Flare.first (pointIn z true) 19
  triple : reports (pointIn z true) 15

theorem release (a : Cancel.Held z 7) (h : word z 6 8≠219) : Release z := by
  have u := begins a h
  have v : Band (step (pointIn z true)) 6 (Cancel.color 8) 8 secondMask :=
    u.next (by decide +kernel : Valid (Cancel.color 7) false 8 firstMask secondMask)
  have w : Band (run (pointIn z true) 2) 6 (Cancel.color 9) 8 thirdMask :=
    v.next (by decide +kernel : Valid (Cancel.color 8) false 8 secondMask thirdMask)
  have m : Band (run (pointIn z true) 3) 6 (Cancel.color 10) 8 fourthMask :=
    w.next (by decide +kernel : Valid (Cancel.color 9) false 8 thirdMask fourthMask)
  have p := incoming m
  refine ⟨raw a,by rw [pointIn,Growth.replace,if_pos rfl],fun _ e => if_neg e,?_,p,?_,?_⟩
  · have f := (by decide +kernel : ∀i : Fin 256,thirdMask.testBit i.val=true →
        i.val.testBit 0=false ∧ i.val.testBit 3=false)
      ⟨word _ _ 8,Center.Reverse.short ..⟩ w.2
    dsimp only at f
    rw [word_bit _ _ (by decide),word_bit _ _ (by decide)] at f
    change run (pointIn z true) 2 6=false ∧ run (pointIn z true) 2 9=false at f
    simp [aWord,f.1,f.2]
  · constructor
    · rw [show 19=3+16 by decide,run_add];exact p.alarm.1
    intro i l
    by_cases e : i<3
    · rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl
      · exact u.1.quiet (by decide) (by decide)
      · exact v.1.quiet (by decide) (by decide)
      exact w.1.quiet (by decide) (by decide)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
    rw [run_add];exact p.alarm.2 _ (by omega)
  have g (i : Nat) (l : i≤12) : run (pointIn z true) (3+i) 4=sample i := by
    rw [run_add];exact p.column l
  refine ⟨⟨13,rfl,g 10 (by decide),g 11 (by decide),g 12 (by decide)⟩,?_⟩
  rintro t l ⟨i,rfl,e,f,d⟩
  by_cases b : i<3
  · have j : pointIn z true 4=false := (u.1 4 (by decide)).trans (by decide)
    have k : run (pointIn z true) 3 4=false := g 0 (by decide)
    rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl
    · exact Bool.false_ne_true (j.symm.trans e)
    · exact Bool.false_ne_true (k.symm.trans d)
    exact Bool.false_ne_true (k.symm.trans f)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt b)
  rw [g _ (by omega)] at e
  rw [Nat.add_assoc,g _ (by omega)] at f d
  exact (by decide +kernel : ∀i : Fin 10,¬(sample i.val=true ∧ sample (i.val+1)=true ∧
    sample (i.val+2)=true)) ⟨j,by omega⟩ ⟨e,f,d⟩

end Veto

end Nand

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
