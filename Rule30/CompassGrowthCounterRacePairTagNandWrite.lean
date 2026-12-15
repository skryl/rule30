import Rule30.CompassGrowthCounterRacePairTagNandGate

/-!
The generated pair reaches the head two and eleven ticks
after the first input command. A seven-cell prefix certificate
keeps the second read at site 8, despite an arbitrary exterior.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Nand
open Queue.Flare (Valid Band back bit)
open Center (word_bit)
open Center.Reverse (word)

private def trim : Nat → Nat
  | 0 => 0x4000400040004040400040004000404
  | 1 => 0x4000440040004400000040004000440
  | 2 => 0x400000004000000040000000400000
  | 3 => 0x40000000400000004000000040000
  | 4 => 0x10000000000000001000000000000000
  | 5 => 0x800000000000000080
  | 6 => 0x200000000000000020000
  | 7 => 0x4000000040000000400000000000000
  | 8 => 0x400000
  | 9 => 0x40000000000000004000000000000
  | 10 => 0x4000000000000000
  | _ => 0x40000000000000004

private def center (t : Nat) : Int := 8-↑(t/2)
private def angle (t : Nat) := Queue.Flare.phase (2+t)

private theorem valid (n : Nat) (h : n<11) :
    Valid (angle n) (decide (n%2=1)) 7 (trim n) (trim (n+1)) := by
  rcases show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel


variable {z : Row} {t : Nat}

private theorem base (a : Cycle z) :
    Band (step (pointIn z false)) (center 0) (angle 0) 7 (trim 0) := by
  have b := gate_of a
  have r : Cancel.Held (step z) 10 := a 1
  have h := (by decide +kernel : ∀v : Fin 512,(Cancel.limit 10).testBit v.val=true →
      v.val.testBit 5=true ∨ v.val.testBit 6=false ∧ v.val.testBit 7=false)
    ⟨word _ _ 9,Center.Reverse.short ..⟩ r.2
  dsimp only at h
  repeat' rw [word_bit _ _ (by decide)] at h
  refine ⟨b.arrival.1,?_⟩
  have p : ∀v : Fin 128,v.val.testBit 0=false → v.val.testBit 1=true →
      v.val.testBit 2=false →
      (v.val.testBit 3=true ∨ v.val.testBit 4=false ∧ v.val.testBit 5=false) →
      (trim 0).testBit v.val=true := by decide +kernel
  obtain ⟨_,v,w,d⟩ := b.pins false
  apply p ⟨word _ _ 7,Center.Reverse.short ..⟩
  · rw [word_bit _ _ (by decide)];exact v
  · rw [word_bit _ _ (by decide)];exact w
  · rw [word_bit _ _ (by decide)];exact d
  repeat' rw [word_bit _ _ (by decide)]
  rw [b.copy]
  simp only [put,Growth.replace,if_neg (by decide : center 0+↑(3:Nat)≠9),
    if_neg (by decide : center 0+↑(4:Nat)≠9),if_neg (by decide : center 0+↑(5:Nat)≠9)]
  exact h

private theorem trim_run (a : Cycle z) (h : t≤11) :
    Band (run (step (pointIn z false)) t) (center t) (angle t) 7 (trim t) := by
  induction t with
  | zero => exact base a
  | succ t ih =>
    have g := (ih (by omega)).next (valid _ h)
    rw [show center t-back (decide (t%2=1))=center (t+1) by
      unfold center back;split <;> simp_all only [decide_eq_true_eq] <;> omega] at g
    apply g.phase
    unfold angle Queue.Flare.phase back
    split <;> simp_all only [decide_eq_true_eq] <;> omega


structure Last (z : Row) : Prop where
  six : z 6=true
  seven : z 7=true
  eight : z 8=true
  nine : z 9=false
  route : step z 6=false

theorem last (a : Cycle z) : Last (run (pointIn z false) 11) := by
  have v := (by decide +kernel : ∀i : Fin 128,(trim 10).testBit i.val=true →
    i.val.testBit 3=true ∧ i.val.testBit 4=true ∧ i.val.testBit 5=true ∧ i.val.testBit 6=false)
    ⟨word _ _ 7,Center.Reverse.short ..⟩ (trim_run a (by decide : 10≤11)).2
  have w := (by decide +kernel : ∀i : Fin 128,(trim 11).testBit i.val=true →
    i.val.testBit 3=false)
    ⟨word _ _ 7,Center.Reverse.short ..⟩ (trim_run a (by decide : 11≤11)).2
  dsimp only at v w
  repeat' rw [word_bit _ _ (by decide)] at v
  rw [word_bit _ _ (by decide)] at w
  rw [show 11=1+10 by decide,run_add]
  exact ⟨v.1,v.2.1,v.2.2.1,v.2.2.2,w⟩

theorem Last.write (a : Last z) (v : Bool) :
    step (pointIn z v) 8=(!v) ∧ readB (step (pointIn z v))=(!v) := by
  have f : step (pointIn z v) 6=false := by
    rw [←a.route,step,step]
    simp [pointIn,Growth.replace]
  have e : step (pointIn z v) 8=(!v) := by
    change localRule (pointIn z v 7) (pointIn z v 8) (pointIn z v 9)=_
    simp [pointIn,Growth.replace,a.seven,a.nine,localRule]
  rw [readB,f]
  exact ⟨e,e⟩

theorem Last.read (a : Last z) : readA z=true ∧ readB (step z)=false := by
  have g : pointIn z true=z := by
    funext i
    rw [pointIn,Growth.replace]
    split
    · rename_i h
      rw [h,a.eight]
    rfl
  have h := (a.write true).2
  rw [g] at h
  exact ⟨a.eight,h⟩

/-- Between the first generated read and the final zero there is
no extra leading 10 at the aperture. -/
theorem pair_safe (a : Cycle z) (l : 2≤t) (h : t≤12) :
    ¬(run (pointIn z false) t 7=true ∧ run (pointIn z false) t 8=false) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤t by omega)
  rw [run_add]
  have g := trim_run a (by omega : d≤11)
  by_cases e : d=1
  · subst d
    intro p
    have f := g.1 7 (by decide)
    exact Bool.false_ne_true ((p.1.symm.trans (f.trans (by decide))).symm)
  have v : ∀u : Fin 12,2≤u.val → ∀w : Fin 128,(trim u.val).testBit w.val=true →
      ¬(w.val.testBit (u.val/2-1)=true ∧ w.val.testBit (u.val/2)=false) := by decide +kernel
  have q := v ⟨d,by omega⟩ (by dsimp;omega) ⟨word _ _ 7,Center.Reverse.short ..⟩ g.2
  dsimp only at q
  rw [word_bit _ _ (by omega),word_bit _ _ (by omega),
    show center d+↑(d/2-1:Nat)=7 by unfold center;omega,
    show center d+↑(d/2:Nat)=8 by unfold center;omega] at q
  exact q

end Nand

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
