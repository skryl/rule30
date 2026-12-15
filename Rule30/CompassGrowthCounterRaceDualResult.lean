import Rule30.CompassGrowthCounterRaceDualWall

/-!
A low selector at the first reachable Y terminal causes the early
report. Otherwise the X socket opens, with its own independent
choice between a later report and infinite silence.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Dual
open Queue.Flare (lit)
open Stop (detector)
open Select (spin)

variable {x y i t : Nat} {b : Bool}

theorem early (a : t+16≤change x) :
    detector.fires (run (board x y b) t) ↔ detector.fires (run (rail y b) t) := by
  rw [Stop.fires,Stop.fires,lit,lit,ahead _ _ _ _ (by unfold right;omega),
    ahead _ _ _ _ (by unfold right;omega),ahead _ _ _ _ (by unfold right;omega),
    ahead _ _ _ _ (by unfold right;omega)]

theorem wins (l : y≤x) (h : spin b y=false) :
    detector.fires (run (board x y b) (due y)) ∧
      ∀ t<due y,¬detector.fires (run (board x y b) t) := by
  have g : due y+16≤change x := by have a := order l; unfold due change;omega
  exact ⟨(early g).mpr (sent y b h).1,fun t a f =>
    (sent y b h).2 t a ((early (by omega : t+16≤change x)).mp f)⟩

theorem quiet (h : Continues x y b) (l : t≤change x) :
    ¬detector.fires (run (board x y b) t) := by
  intro q
  by_cases e : t+16≤change x
  · have g := (early e).mp q
    cases v : spin b y
    · have f : x<y := h.resolve_right (by rw [v];decide)
      have p := twice f
      have r := room x
      exact (sent _ _ v).2 t (by unfold change at e;unfold due;omega) g
    exact held _ _ v ⟨_,g⟩
  rw [Stop.fires,lit,below h l (by decide),below h l (by decide),
    below h l (by decide),below h l (by decide)] at q
  exact dark x (t:=t) (d:=change x-t) (by omega) (by omega) q

theorem later (h : Continues x y b) (f : out (phase x)=false) :
    detector.fires (run (board x y b) (change x+26)) ∧
      ∀ t<change x+26,¬detector.fires (run (board x y b) t) := by
  have w : Queue.Flare.first (run (board x y b) (change x)) 26 :=
    (installed h).1.sent ((installed h).2.trans f)
  have g := w.shift (fun _ t a => quiet h (Nat.le_of_lt t) ((Stop.fires _).mpr a))
  exact ⟨(Stop.fires _).mpr g.1,fun _ t e => g.2 _ t ((Stop.fires _).mp e)⟩

theorem silent (h : Continues x y b) (f : out (phase x)=true) :
    ¬detector.eventually (board x y b) := by
  rintro ⟨t,q⟩
  by_cases a : change x≤t
  · apply (armed h f).quiet
    exact ⟨t-change x,by rwa [←run_add,Nat.add_sub_of_le a]⟩
  exact quiet h (by omega) q

theorem verdict (x y : Nat) (b : Bool) :
    detector.eventually (board x y b) ↔
      (y≤x ∧ spin b y=false) ∨ out (phase x)=false := by
  by_cases h : y≤x ∧ spin b y=false
  · exact iff_of_true ⟨_,(wins h.1 h.2).1⟩ (.inl h)
  have a : Continues x y b := by
    by_cases l : y≤x
    · exact .inr (by cases v : spin b y; exact False.elim (h ⟨l,v⟩);rfl)
    exact .inl (by omega)
  rw [or_iff_right h]
  cases g : out (phase x)
  · exact iff_of_true ⟨_,(later a g).1⟩ rfl
  exact iff_of_false (silent a g) (by decide)

theorem safe (l : t<due y) (p : t≤change x) : ¬detector.fires (run (board x y b) t) := by
  by_cases h : x<y
  · exact quiet (.inl h) p
  cases e : spin b y
  · exact (wins (by omega) e).2 t l
  exact quiet (.inr e) p

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Dual
