import Rule30.CompassGrowthCounterRaceCascadeAdvance

/-!
Prepend the comparison of X with the fixed table bound P. All
later probes go in the negative field only, with a fixed left
exterior. No later probe affects an earlier mismatch.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade
open Stop (detector)
open Queue.Flare (lit Base)

def field (p : Nat) (ns : List Nat) :=
  load (Cancel.lower p) (meet p) (layout p (meet p) ns)
def board (p x : Nat) (ns : List Nat) : Row := fun j =>
  if j<0 then field p ns j else upper (x+1) j

variable (p x : Nat) (ns : List Nat)

theorem base_low : Low (Cancel.seed p x) (Cancel.lower p) := by
  intro j l
  have f := beneath (j:=j) (t:=0) (Nat.zero_le (meet p)) (Nat.zero_le (meet x)) (by omega)
  rw [run,run] at f
  exact f

theorem board_low : Low (board p x ns) (field p ns) := by
  intro j l
  by_cases e : j<0
  · rw [board,if_pos e]
  have f := (pull (Cancel.lower p) (meet p) (layout p (meet p) ns)).2
    0 (Nat.zero_le _) j (by omega)
  rw [run,run] at f
  rw [field,f,←base_low p x _ l,board,Cancel.seed,if_neg e,if_neg e]

theorem board_high (j : Int) (l : 6≤j) : board p x ns j=Cancel.seed p x j := by
  rw [board,Cancel.seed,if_neg (by omega),if_neg (by omega)]

theorem shield {t : Nat} {j : Int} (h : t≤meet p+34) (l : -2≤j) :
    run (board p x ns) t j=run (Cancel.seed p x) t j :=
  change (base_low p x) (board_low p x ns) (board_high p x ns) (by omega)

theorem before {t : Nat} (h : t≤meet p+34) :
    lit (run (board p x ns) t) ↔ lit (run (Cancel.seed p x) t) := by
  rw [lit,lit,shield _ _ _ h (by decide),shield _ _ _ h (by decide),
    shield _ _ _ h (by decide),shield _ _ _ h (by decide)]

theorem mount :
    Mount (Cancel.lower p) (layout p (meet p) ns)
      (Cancel.seed p p) (board p p ns) (meet p) :=
  ⟨board_low _ _ _,board_high _ _ _,fun _ h _ l => beneath h h (by omega)⟩

theorem fit (g : Spaced p (meet p) ns) {j : Int} (l : j<6) :
    run (field p ns) (meet p) j=layout p (meet p) ns j := by
  rw [field,(pull _ _ _).1,splice]
  split
  · rfl
  rw [clear_seam g (by omega),medium,(Cancel.under _).1,Cancel.target,Growth.replace,if_neg (by omega)]

theorem install (g : Spaced p (meet p) ns) :
    Ready p (meet p) ns (run (board p p ns) (meet p)) := by
  have a := mount p ns
  constructor
  · intro j l
    exact (a.below (Nat.le_refl _) _ l).trans (fit _ _ g l)
  rw [a.sameStamp (Nat.le_refl _)]
  exact (Feedback.after p (Nat.le_refl _)).2

variable {p x : Nat}

theorem high (h : p<x) : Queue.Flare.first (board p x ns) (meet p+34) :=
  ⟨(before _ _ _ (by omega)).mpr (xWins h).1,
    fun t l f => (xWins h).2 _ l ((before _ _ _ (by omega)).mp f)⟩

theorem low (h : x<p) : Queue.Flare.first (board p x ns) (meet x+23) := by
  have q : meet x+23≤meet p+34 := by unfold meet base;omega
  exact ⟨(before _ _ _ q).mpr (yWins h).1,
    fun t l f => (yWins h).2 _ l ((before _ _ _ (by omega)).mp f)⟩

theorem safe {i t : Nat} (a : i≤p) (b : i≤x) (h : t≤meet i) :
    ¬detector.fires (run (board p x ns) t) := by
  have g : t≤meet p := by unfold meet base at *;omega
  rw [Stop.fires,before _ _ _ (by omega)]
  exact Cancel.safe g (by unfold meet base at *;omega)

theorem compareRead {i : Nat} (a : i≤p) (b : i≤x) :
    let z := run (board p x ns) (meet i)
    z 13=decide (i=x) ∧ step z 7=decide (i=p) ∧ ∀ v,step (Growth.replace z 6 v) 7=v := by
  have e (j : Int) (l : 6≤j) :
      run (board p x ns) (meet i) j=observed p x i j :=
    shield _ _ _ (by unfold meet base;omega) (by omega)
  dsimp only
  rw [e 13 (by decide),(over a b).2]
  have f := xTest a b
  simp only [step,show (7:Int)-1=6 by decide,show (7:Int)+1=8 by decide,Growth.replace,
    e 6 (by decide),e 7 (by decide),e 8 (by decide),f.1,f.2.1,f.2.2]
  simp [localRule]

theorem verdict (p x : Nat) (g : Spaced p (meet p) ns) :
    detector.eventually (board p x ns) ↔ x≠p ∨ ∃ n∈ns,send (phase n)=true := by
  by_cases h : x=p
  · subst x
    have b := (install p ns g).verdict g
    simp only [ne_eq,not_true_eq_false,false_or]
    constructor
    · rintro ⟨t,f⟩
      by_cases l : t≤meet p
      · exact False.elim (safe ns (Nat.le_refl p) (Nat.le_refl p) l f)
      exact b.mp ⟨t-meet p,by rw [←run_add,Nat.add_sub_of_le (by omega)];exact f⟩
    intro l
    obtain ⟨t,f⟩ := b.mpr l
    exact ⟨_,by rw [run_add];exact f⟩
  rw [iff_true_intro (Or.inl h),iff_true]
  rcases Nat.lt_or_gt_of_ne h with l|l
  · exact ⟨_,(Stop.fires _).mpr (low ns l).1⟩
  exact ⟨_,(Stop.fires _).mpr (high ns l).1⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade
