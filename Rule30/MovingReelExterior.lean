import Rule30.MovingReelShuttle

/-! One period-9,346 field and a blank eastern exterior suffice
for every input and finite list of mode choices followed by
the first command forever. -/
namespace Rule30.MovingReel

theorem background.period (j : Int) : background (j-9346)=background j := by
  obtain ⟨b,s,h⟩ := phase 1
  rw [show background=run (weave 444) 1 by rfl,h]
  change cloth (silk b) (j-9346+s)=cloth (silk b) (j+s)
  unfold cloth
  congr 2
  omega

theorem background.atDate (k : Nat) (i : Int) :
    run background (date k) i=weave 2430 (i+47572+8*↑k) := by
  rw [show background=run (weave 444) 1 by rfl,←run_add,
    show 1+date k=2*(51541+7*k) by unfold date;omega,weave.even,weave,cloth,cloth]
  congr 2
  omega

variable {x : Row} {p : Modes} {s : Register} {n : Nat}

theorem Steady.agree (h : Steady p n) (g : Running (station x) p s)
    (i : Int) (l : i≤ -50003-8*↑n) :
    run x (date n) i=run background (date n) i := by
  let j := i+47572+8*↑n
  have z := ((g.each n).1.trans h.loaded) j (by unfold j;omega)
  rw [physicalLap,show position n+j=i by unfold j position;omega,roll,
    if_pos (by unfold j;omega)] at z
  rw [background.atDate]
  exact z

theorem commonField (a b c d e : Bool) (h : Steady p n) :
    (∀ i≤(-50003:Int)-8*↑n-132*↑(date n),loop a b c d e p i=background i) ∧
    (∀ i≥57,loop a b c d e p i=false) := by
  refine ⟨background.back (h.agree (loop.running a b c d e p)),?_⟩
  intro i l
  rw [loop,layout,if_neg (by omega),if_neg (by omega)]

end Rule30.MovingReel
