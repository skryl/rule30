import Rule30.CompassBellCrestClimbPairing

/-!
On a two-delimiter tape the signed walk between the delimiters
grows by a factor of at least two per unmarked pass. The first
report can be delayed arbitrarily while a tape of the very same
length remains silent and grows forever.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb
open Pulse (Word)
open Aligned (First)
open Watched (alarm)

variable {w : Word} {d : Nat}

theorem units (h : Ready (sample w) d) : series.elapsed (sample w) d=3*d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have e : Ready (sample w) d := fun i l => h i (by omega)
    rw [Series.next,series.aligned _ _ e,
      show series.width (Aligned.frame target (target.start (sample w)) d)=3 from (agree e).1,ih e]
    omega

theorem timed (h : First target (target.start (sample w)) d) :
    ∃ t,1200*d+301≤t ∧ t≤1200*d+1101 ∧ Watched.Control.First (row (sample w)) t := by
  obtain ⟨i,l,r,g⟩ := interval h
  rw [Series.next,series.aligned _ _ h.1,
    show series.width (Aligned.frame target (target.start (sample w)) d)=3 from (agree h.1).1,units h.1] at r
  rw [units h.1] at l
  exact ⟨_,by omega,by omega,g⟩

theorem measure (u : Word) : (feed (signs u)).length=7*u.length := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [show feed (signs (b::u))=token (some b)++feed (signs u) from rfl,
      List.length_append,ih,show (token (some b)).length=7 from rfl,List.length_cons]
    omega

theorem sampleLength (w : Word) : (sample w).length=28+7*w.length := by
  have e := measure w
  rw [feed] at e
  rw [sample,feed,List.flatMap_append,show closed w=signs w++[E] from rfl,
    List.flatMap_append,List.length_append,List.length_append,e,
    show ((closed []).flatMap token).length=14 from rfl,
    show ([E].flatMap token).length=14 from rfl]
  omega

theorem growth (h : Ready (sample w) d) :
    28+7*(2^d*w.length)≤(Plan.erase (current (sample w) d).cells).length ∧
    (Plan.erase (current (sample w) d).cells).length≤28+7*(3^d*w.length) := by
  obtain ⟨g,u,b,r⟩ := linked h
  have z := Rise.growing g
  rw [r.2,Rise.length] at z
  rw [show Plan.erase (current (sample w) d).cells=sample u from b.2,sampleLength]
  omega

theorem language (w : Word) : reaches (sample w) ↔ w.count true≠w.count false := by
  rw [←Rise.classification w,reaches,←target.source_start,target.reach_iff,
    ←Rise.target.source_start,Rise.target.reach_iff]
  constructor
  · rintro ⟨d,g⟩
    apply Classical.byContradiction
    intro b
    have h : Rise.Ready w d := fun i _ m => b ⟨i,m⟩
    exact b ⟨d,(agree (ready.mpr h)).2.mp g⟩
  rintro ⟨d,g⟩
  apply Classical.byContradiction
  intro b
  have h : Ready (sample w) d := fun i _ m => b ⟨i,m⟩
  exact b ⟨d,(agree h).2.mpr g⟩

theorem delayed (d : Nat) :
    (sample (Rise.up d)).length=28+7*2^d ∧
    First target (target.start (sample (Rise.up d))) d ∧
    ∃ t,1200*d+301≤t ∧ t≤1200*d+1101 ∧
      Watched.Control.First (row (sample (Rise.up d))) t := by
  obtain ⟨l,e,_⟩ := Rise.rising d
  exact ⟨by rw [sampleLength,l],paired.mpr e,timed (paired.mpr e)⟩

theorem silent (d : Nat) :
    (sample (Rise.level d)).length=28+7*2^(d+1) ∧
    (∀ i,Ready (sample (Rise.level d)) i ∧
      28+7*(2^i*2^(d+1))≤(Plan.erase (current (sample (Rise.level d)) i).cells).length) ∧
    ¬alarm.eventually (row (sample (Rise.level d))) := by
  obtain ⟨l,g,z⟩ := Rise.flat d
  refine ⟨by rw [sampleLength,l],fun i => ⟨ready.mpr (g i).1,?_⟩,?_⟩
  · rw [←l];exact (growth (ready.mpr (g i).1)).1
  rw [exact,language,←Rise.classification,←Rise.exact]
  exact z

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb
