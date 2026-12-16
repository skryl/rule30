import Rule30.CompassGrowthCounterRacePairTagShiftColumnDry

/-!
The clock works for any continuing signal whose phases 3 through
10 have the fixed pattern 00000010. The other three phases in
each period are entirely unconstrained by this lemma.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Column
open Center.Reverse (word)

def fixedPart (f : Signal) (T : Nat) :=
  ∀u,3≤u%11 → f (T+u)=decide (u%11=9)

def frame (a b c : Bool) (i : Nat) :=
  if i%11=0 then a else if i%11=1 then b else if i%11=2 then c else decide (i%11=9)

variable {s T t : Nat} {z : Row} {f : Signal}

private theorem possible (s : Nat) (h : 3≤s) (l : s<11) :
    ∀v : Fin 512,(Cancel.limit s).testBit v.val=true → v.val.testBit 2=decide (s=9) := by
  rcases show s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem invariant (h : Cancel.Held z s) (a : 3≤s) (l : s<11) :
    z 8=decide (s=9) := by
  have p := possible _ a l ⟨word _ _ 9,Center.Reverse.short ..⟩ h.2
  dsimp only at p
  rw [Center.word_bit _ _ (by decide)] at p
  exact p

private theorem frames (a b c : Bool) (s : Fin 11) : regular (frame a b c) s.val := by
  cases a <;> cases b <;> cases c <;> unfold regular <;> decide +revert +kernel

theorem permanent (h : fixedPart f T) (a : T%11=0) (l : T≤t) : regular f t := by
  let v (j : Nat) := f (t+(11+j-t%11)%11)
  apply match_at (g:=frame (v 0) (v 1) (v 2)) (u:=t%11) _ (by omega)
    (frames _ _ _ ⟨t%11,by omega⟩)
  intro j m
  rw [frame]
  split
  · unfold v;congr 2;omega
  split
  · unfold v;congr 2;omega
  split
  · unfold v;congr 2;omega
  have e : f (t+j)=f (T+(t+j-T)) := by congr 1;omega
  rw [e,h _ (by omega)]
  congr 2
  omega

end Column

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
