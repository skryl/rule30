import Rule30.CompassBellCrestAlignedBank

/-!
No scheduled launches and no auxiliary signal. Two ordinary,
stationary detectors are equivalent to marked halting on every
input for every table satisfying the phase alignment condition.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Aligned
open Pulse (Word)
open Plan (Target)
open Queue.Flare (first)
open Ribbon (trigger)

variable {u : Word} {i : Nat}

theorem High.member (e : High u i) : true∈u := by
  obtain ⟨l,h⟩ := List.getElem?_eq_some_iff.mp e.1
  exact List.mem_iff_getElem.mpr ⟨i,l,h⟩

theorem High.le (e : High u i) {j : Nat} (h : u[j]?=some true) : i≤j := by
  by_cases f : j<i
  · exact False.elim (e.2 _ f h)
  omega

theorem earliest (e : true∈u) : ∃ i, High u i := by
  obtain ⟨i,l,h⟩ := List.mem_iff_getElem.mp e
  have q := List.getElem?_eq_some_iff.mpr ⟨l,h⟩
  clear l h
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases g : ∃ j<i,u[j]?=some true
    · obtain ⟨j,a,b⟩ := g
      exact ih _ a b
    exact ⟨i,q,fun j a b => g ⟨j,a,b⟩⟩

theorem signalAt (w : Word) (h : High u i) :
    let x := Ribbon.code.row (image u w)
    Early.First x 9 (11+286*i) ∧ first x (40+286*i) := by
  have g : first (Ribbon.code.row (image u w)) (40+286*i) := by
    rw [Ribbon.encoded]
    exact Ribbon.fired ((discrepancy u w i).mpr h)
  refine ⟨(Ribbon.delayed _ _).mpr ?_,g⟩
  rwa [show 11+286*i+29=40+286*i by omega]

theorem quiet (w : Word) (h : true∉u) :
    let x := Ribbon.code.row (image u w)
    ¬trigger.eventually x ∧ ¬Relay.alarm.eventually x := by
  dsimp only
  rw [Ribbon.localNow,←Ribbon.localized]
  have e : ¬Relay.alarm.eventually (Ribbon.code.row (image u w)) := by
    rintro ⟨t,f⟩
    rw [Relay.literal,Ribbon.encoded] at f
    exact Ribbon.silent ((clean u w).mpr h) ⟨t,f⟩
  exact ⟨e,e⟩

variable (p : Target)

def address (w : Word) := image (diagram p w) w
def code := Growth.recode Ribbon.code (address p)

private theorem reindex (e : Encoding) (f : Word → Word) (w : Word) :
    (Growth.recode e f).row w=e.row (f w) := rfl

theorem encoded (w : Word) : (code p).row w=Ribbon.code.row (image (diagram p w) w) :=
  reindex Ribbon.code (address p) w

theorem budget (w : Word) :
    (code p).left.bits.length=143 ∧ (code p).right.bits.length=1 ∧
    (code p).start w=9 ∧ ((code p).data w).length=
      4647+1606*(3*(w.length*p.prog.size+w.length)) := by
  have h := Ribbon.budget (address p w)
  rw [address,size,layoutSize] at h
  simp only [code,Growth.recode,address]
  exact h

theorem upper (w : Word) :
    trigger.eventually ((code p).row w) ↔ true∈diagram p w := by
  rw [encoded]
  constructor
  · intro g
    apply Classical.byContradiction
    exact fun e => (quiet w e).1 g
  intro h
  obtain ⟨i,e⟩ := earliest h
  exact ⟨_,(signalAt w e).1.1⟩

theorem both (a : Fits p) (w : Word) :
    (trigger.eventually ((code p).row w) ↔
      Halts CTS.next p.marked (CTS.initial p.prog w)) ∧
    (Relay.alarm.eventually ((code p).row w) ↔
      Halts CTS.next p.marked (CTS.initial p.prog w)) := by
  have h := (upper p w).trans (any p a w)
  refine ⟨h,?_⟩
  rw [←h,encoded,Ribbon.localized,Ribbon.localNow]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Aligned
