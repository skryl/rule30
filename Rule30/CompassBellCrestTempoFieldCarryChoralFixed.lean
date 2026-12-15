import Rule30.CompassBellCrestTempoFieldCarryChoralBreak

/-! All lengths share common exteriors with any desired margin of extra tests. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
open Pulse (Word)
open Recur


open Recur.Tag (reports)
open Peal (Start deck atTurn alert report radius reaches reportUnique halts entry)

def join (v : Word) (d : Nat) : Row := fun i =>
  if i< -↑(radius v d) then quiet i else seed v i
def fixed (w : Word) (d : Nat) := join (deck w) d

variable {w : Word} {n d t : Nat}

theorem calm (h : ¬∃i,Start w i) (d : Nat) : fixed w d=quiet := by
  funext j
  rw [fixed,join,←programRow,constant h]
  split <;> rfl

theorem cone (w : Word) (d t : Nat) (i : Int) (h : -↑(radius (deck w) d)≤i-↑t) :
    run (fixed w d) t i=run (programRow w) t i := by
  apply light_cone
  intro k l _
  rw [fixed,join,if_neg (by omega)]
  rfl

theorem retained (w : Word) (d t : Nat) (h : t≤reaches w d) :
    sample (fixed w d) t=sample (programRow w) t := by
  apply cone
  unfold reaches radius period at h
  unfold probe radius period
  omega

theorem oak (w : Word) (d t : Nat) (h : t≤reaches w d) :
    run (fixed w d) t Rule30.HiddenTile.Oak.station=
      run (programRow w) t Rule30.HiddenTile.Oak.station := by
  apply cone
  unfold reaches radius period at h
  unfold Rule30.HiddenTile.Oak.station radius period
  omega

theorem word (w : Word) (d t : Nat) (h : t+31290≤reaches w d) :
    Rule30.HiddenTile.Oak.found (run (fixed w d)) t ↔
      Rule30.HiddenTile.Oak.found (run (programRow w)) t := by
  constructor
  · exact fun g i l => (oak w d (t+i) (by omega)).symm.trans (g _ l)
  exact fun g i l => (oak w d (t+i) (by omega)).trans (g _ l)

theorem retainedReports (w : Word) (d t : Nat) (h : t≤reaches w d) :
    reports (fixed w d) t ↔ reports (programRow w) t := by
  constructor
  · rintro ⟨u,⟨p,q⟩,rfl⟩
    exact ⟨u,⟨(word _ _ _ (by omega)).mp p,(word _ _ _ (by omega)).mp q⟩,rfl⟩
  rintro ⟨u,⟨p,q⟩,rfl⟩
  exact ⟨u,⟨(word _ _ _ (by omega)).mpr p,(word _ _ _ (by omega)).mpr q⟩,rfl⟩

theorem exactAt (h : Start w n) (d : Nat) :
    firstLoss (fixed w d) (onset n) ∧
    run (fixed w d) (contact n) (-8580)=true ∧ report (fixed w d) (alert n) := by
  have q := h.margin d
  have e := timing n
  refine ⟨beat ?_ (by unfold onset;omega),?_,?_⟩
  · refine ⟨fun i u => (retained w d i (by omega)).trans ((disruption h).before _ u),?_⟩
    exact fun p => (disruption h).different ((retained w d (onset n) (by omega)).symm.trans p)
  · rw [cone w d _ _ (by unfold reaches at q;omega),(rawHead h).2]
  exact ⟨(retainedReports _ _ _ q).mpr (firstReport h).1,
    fun i u v => (firstReport h).2 i u ((retainedReports _ _ i (by omega)).mp v)⟩

theorem combined (w : Word) (d t : Nat) :
    firstLoss (fixed w d) t ↔ report (fixed w d) (t+31803) := by
  by_cases q : ∃n,Start w n
  · obtain ⟨n,h⟩ := q
    have f := exactAt h d
    have e := timing n
    constructor
    · intro p
      rw [unique p f.1,←e.2.1]
      exact f.2.2
    intro p
    have r := reportUnique p f.2.2
    rw [show t=onset n by omega]
    exact f.1
  rw [calm q]
  exact iff_of_false (fun v => cadence.safe t v.1) (fun v => silent _ v.1)

theorem complete (w : Word) (d : Nat) :
    ((∃t,lost (fixed w d) t) ↔ Halts CTS.next Chime.target.marked (entry w)) ∧
    ((∃t,reports (fixed w d) t) ↔ Halts CTS.next Chime.target.marked (entry w)) := by
  rw [halts]
  by_cases q : ∃n,Start w n
  · obtain ⟨n,h⟩ := q
    have f := exactAt h d
    exact ⟨iff_of_true ⟨_,f.1.1⟩ ⟨n,h⟩,iff_of_true ⟨_,f.2.2.1⟩ ⟨n,h⟩⟩
  rw [calm q]
  exact ⟨iff_of_false (by rintro ⟨t,g⟩;exact cadence.safe _ g) q,
    iff_of_false (by rintro ⟨t,g⟩;exact silent _ g) q⟩


end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
