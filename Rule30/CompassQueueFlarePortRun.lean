import Rule30.CompassQueueFlarePortReady

/-! Read the live guard and data bits before the eleven-tick wait.
A request launches an alarm. A matched pair rearms the entrance.
The first request can be arbitrarily late or absent. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Port
open Center (word_bit)
open Center.Reverse (word)

variable {x : Row} {a : Int} {j n : Nat}

theorem Waiting.matching (h : Waiting x a) : x (a+7)=x (a+8) := by
  rw [←show (word x a 9).testBit 7=x (a+7) from word_bit x a (by decide),
    ←show (word x a 9).testBit 8=x (a+8) from word_bit x a (by decide)]
  rcases h.words with e|e <;> rw [e] <;> decide

theorem Call.pair (h : Call x a) : x (a+7)=false ∧ x (a+8)=true := by
  rw [←show (word x a 9).testBit 7=x (a+7) from word_bit x a (by decide),
    ←show (word x a 9).testBit 8=x (a+8) from word_bit x a (by decide),h.2]
  decide

theorem Good.next (h : Good x a) (e : ¬(x (a+7)=false ∧ x (a+8)=true)) :
    Good (run x 11) a := by
  rcases h with h|h
  · exact h.later
  exact False.elim (e h.pair)

theorem Good.releases (h : Good x a) :
    word (run x 11) a 4≠8 ↔ x (a+7)=false ∧ x (a+8)=true := by
  rcases h with h|h
  · rw [h.later.armed.2,h.matching]
    cases x (a+8) <;> decide
  rw [h.launch,h.pair.1,h.pair.2]
  decide

theorem before (h : Ready x a) (e : ∀ k<j,¬request x a k) :
    Good (run x (11*j)) a := by
  induction j with
  | zero => exact h.good
  | succ j ih =>
    rw [Nat.mul_succ,run_add]
    exact (ih (fun k hk => e k (by omega))).next (e _ (by omega))

theorem qualified (h : Ready x a) (e : ∀ k<j,¬request x a k) :
    low x a j ↔ request x a j := by
  have g := before h e
  rw [low,run_add,run_add]
  exact g.armed.aperture.symm.trans g.releases

theorem quiet (h : Ready x a) :
    (∀ k<j,¬low x a k) ↔ ∀ k<j,¬request x a k := by
  induction j with
  | zero => exact ⟨fun _ k e => False.elim (by omega),fun _ k e => False.elim (by omega)⟩
  | succ j ih =>
    constructor
    · intro e k hk
      have b := ih.mp (fun i hi => e i (by omega))
      rw [←qualified h (fun i (hi : i<k) => b i (by omega))]
      exact e k hk
    intro e k hk
    rw [qualified h (fun i hi => e i (by omega))]
    exact e k hk

theorem firstLow (h : Ready x a) (j : Nat) :
    Flare.firstLow x a j ↔ firstRequest x a j := by
  constructor
  · intro e
    have v := (quiet h).mp e.2
    exact ⟨(qualified h v).mp e.1,v⟩
  intro e
  exact ⟨(qualified h e.2).mpr e.1,(quiet h).mpr e.2⟩

theorem time (h : Ready x (site n)) (t : Nat) :
    first x t ↔ ∃ j,firstRequest x (site n) j ∧ t=11*j+11+flightTime n := by
  rw [h.armed.time]
  simp only [firstLow h]

theorem exact (h : Ready x (site n)) :
    rings x ↔ ∃ j,request x (site n) j := by
  rw [h.armed.heard]
  constructor
  · rintro ⟨j,b⟩
    apply Classical.byContradiction
    intro e
    exact (quiet h (j:=j+1)).mpr (fun k _ v => e ⟨k,v⟩) j (by omega) b
  rintro ⟨j,b⟩
  apply Classical.byContradiction
  intro e
  exact (quiet h (j:=j+1)).mp (fun k _ v => e ⟨k,v⟩) j (by omega) b

theorem matching (h : Ready x a) (e : ∀ k≤j,¬request x a k) :
    run x (11*j) (a+7)=run x (11*j) (a+8) := by
  rcases before (j:=j) h (fun k hk => e k (by omega)) with g|g
  · exact g.matching
  exact False.elim (e j (by omega) g.pair)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Port
