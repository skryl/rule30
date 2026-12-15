import Rule30.CompassBellApertureSevenSoundPortClashSwitch

/-! Each live comparison has a real one-cell intervention. This
includes unboundedly many early contacts. The ordinary orbit uses
no interventions or schedule to determine the verdict. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Clash
open Watched.Control.Seven.Edge Packet
open Sound.Port (West)
open Stride (lane lowerMany)

def second (x : Row) (j : Nat) := run x (date j+3)
def within (x : Row) := ∃u≤24,Sound.alarmBit.fires (run x u)

variable {m n j : Nat} {x y : Row}

theorem switch (x : Row) : tap x 7= !x 7 ∧ ∀i,i≠7 → tap x i=x i := by
  simp [tap,Sentry.flip,Tower.trial]
  intro i h
  exact fun g=>False.elim (h g)

theorem shifted (l : j<m) (n : Nat) :
    ∀u≤24,∀i : Int,-3≤i → i≤0 →
      run (tap (second (row m n) j)) u i=run (tap (second (Meet.east n) j)) u i := by
  have e := flight m n (date j+3)
  have r : Rightmost (tap (second (row m n) j)) (tap (second (Meet.east n) j))
      (pin m+↑(date j+3:Nat)) := by
    refine ⟨?_,?_⟩
    · rw [(switch _).2 _ (by unfold pin date;omega),(switch _).2 _ (by unfold pin date;omega)]
      exact e.1
    intro i hi
    by_cases a : i=7
    · rw [a,(switch _).1,(switch _).1,second,second,e.2 _ (by unfold pin date;omega)]
    rw [(switch _).2 _ a,(switch _).2 _ a]
    exact e.2 _ hi
  intro u v i hi _
  exact (r.after u).2 _ (by unfold pin date;omega)

theorem earlyOn (l : j<m) (h : j<n) : Report (tap (second (row m n) j)) 24 := by
  have g : Report (tap (second (Meet.east n) j)) 24 := by
    rw [second,run_add]
    exact (earlier h).beat.open
  exact g.copy (shifted l n)

theorem tiedOn (m : Nat) : Report (tap (second (row m m) m)) 24 := by
  have e := western (Nat.le_refl m)
  rw [decide_eq_true rfl] at e
  rw [second,run_add]
  exact e.beat.open

theorem earlyWestOff (l : m<n) : ¬Sound.alarmBit.eventually (tap (second (row m n) m)) := by
  have e := western (Nat.le_of_lt l)
  rw [decide_eq_false (Nat.ne_of_lt l)] at e
  rw [second,run_add]
  exact e.beat.lock

theorem earlyEastOff (l : n<m) : quietFor (tap (second (row m n) n)) 24 := by
  have u : quietFor (tap (second (Meet.east n) n)) 24 := by
    rw [second,run_add]
    exact (eastern n).beat.mute
  intro i v
  have f := shifted l n i v
  rw [Sound.alarmBit_iff,Sound.face,f _ (by decide) (by decide),f _ (by decide) (by decide),
    f _ (by decide) (by decide),f _ (by decide) (by decide)]
  exact mt (Sound.alarmBit_iff _).mpr (u _ v)

theorem unedited (l : j≤m) (h : j≤n) : within (second (row m n) j) ↔
    ((j=m ∧ j<n) ∨ (j=n ∧ j<m)) := by
  constructor
  · rintro ⟨u,v,f⟩
    rw [second,←run_add] at f
    rcases Nat.lt_trichotomy m n with g|rfl|g
    · by_cases b : j=m
      · exact .inl ⟨b,by omega⟩
      exact False.elim (((westFirst g).earlier _ (by unfold date;omega)).silent f)
    · exact False.elim ((tie m _).silent f)
    by_cases b : j=n
    · exact .inr ⟨b,by omega⟩
    exact False.elim (((eastFirst g).earlier _ (by unfold date;omega)).silent f)
  rintro (⟨rfl,f⟩|⟨rfl,f⟩)
  · refine ⟨11,by decide,?_⟩
    rw [second,←run_add]
    exact (westFirst f).hit
  refine ⟨24,by decide,?_⟩
  rw [second,←run_add]
  exact (eastFirst f).hit

theorem operated (l : j≤m) (h : j≤n) :
    let y := second (row m n) j
    (within y ↔ y 7=false) ∧ (within (tap y) ↔ tap y 7=false) := by
  let y := second (row m n) j
  have e : y 7=(!(decide (j=m) ^^ decide (j=n))) := by
    unfold y second
    rw [run_add]
    exact (reading l h).same
  suffices u : within (tap y) ↔ ¬within y by
    have p : within y ↔ y 7=false := by
      rw [e,show within y ↔ _ from unedited l h]
      rw [show ∀u v : Bool,(!(u ^^ v))=false ↔ u≠v by decide]
      simp only [ne_eq,decide_eq_decide];omega
    exact ⟨p,by rw [u,p,(switch _).1];simp [y]⟩
  rw [show within y ↔ _ from unedited l h]
  rcases Nat.eq_or_lt_of_le l with rfl|b
  · rcases Nat.eq_or_lt_of_le h with rfl|a
    · exact iff_of_true ⟨24,by decide,(tiedOn j).1⟩ (by omega)
    exact iff_of_false (fun ⟨u,_,v⟩=>earlyWestOff a ⟨u,v⟩) (by omega)
  rcases Nat.eq_or_lt_of_le h with rfl|a
  · exact iff_of_false (fun ⟨u,g,v⟩=>earlyEastOff b u g v) (by omega)
  exact iff_of_true ⟨24,by decide,(earlyOn b a).1⟩ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Clash
