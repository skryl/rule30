import Rule30.WatchHeadCanalCounterpointRace

/-! The two dates reuse every station in the last n+90 links.
All verdicts can be read at one site without command timing. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Counterpoint
open Watched.Control.Seven.Edge Sound
open Sound.Port.Vertical (three two)
open Anthem (low3 low2)

variable (n : Nat) (a b : Bool)

/-- The same packet state occurs at the same station on the two
ordinary runs, 1222 ticks apart. -/
theorem shared :
    Pulse (run (board n false true) 1752) (site (n+90)) ∧
    Pulse (run (board n true false) 2974) (site (n+90)) := by
  have e := (complete n false true).accepted rfl
  have l := ((complete n true false).accepted rfl).arrival 18
  rw [show cost (outcome false true) (routine false true)=1752 by decide,
    show site n+41*↑(outcome false true).station=site (n+90) by
      rw [show (outcome false true).station=90 by decide];unfold site;omega] at e
  rw [show cost (outcome true false) (routine true false)=652 by decide,
    show site n+41*↑(outcome true false).station-41*↑(18:Nat)=site (n+90) by
      rw [show (outcome true false).station=108 by decide];unfold site;omega,
    ←run_add,show 652+129*18=2974 by decide] at l
  exact ⟨e,l.2⟩

theorem first (h : a≠b) :
    Port.Vertical.first (three (board n a b)) (tick n a) ∧
    Port.Vertical.first (two (board n a b)) (tick n a) :=
  Anthem.verticalAt (by unfold tick;split <;> omega) (firesAt n a b h)

private theorem detect {y : Nat → Row} {t : Nat} {p : Prop} [Decidable p]
    (date : (t+n)%13=12) (yes : p → Prime.Wire.Broken n y t) (no : ¬p → Prime.Wire.regular n y) :
    ((∃i,low3 y i) ↔ p) ∧ ((∃i,low2 y i) ↔ p) ∧
    ((∃i,alarmBit.fires (y i)) ↔ p) ∧ ((∃i,y (i+13) 0≠y i 0) ↔ p) := by
  by_cases e : p
  · have v := Anthem.verticalAt date (yes e)
    have h := Prime.Wire.disrupted (yes e)
    refine ⟨iff_of_true ⟨_,v.1.1⟩ e,iff_of_true ⟨_,v.2.1⟩ e,iff_of_true ⟨_,h.1⟩ e,
      iff_of_true ⟨t-13,?_⟩ e⟩
    rw [Nat.sub_add_cancel (yes e).delay];exact h.2.1
  have v (i : Nat) := Anthem.clockMiss (t:=i) (fun j _ => no e j)
  have h := Prime.Wire.normalSafe (no e)
  exact ⟨iff_of_false (fun ⟨i,a⟩ => (v i).1 a) e,iff_of_false (fun ⟨i,a⟩ => (v i).2 a) e,
    iff_of_false (fun ⟨i,a⟩ => (h i).1 a) e,iff_of_false (fun ⟨i,a⟩ => a (h i).2) e⟩

theorem result :
    let x := board n a b
    ((∃i,three x i) ↔ marked a b) ∧ ((∃i,two x i) ↔ marked a b) ∧
    (alarmBit.eventually x ↔ marked a b) ∧ (Failed x ↔ marked a b) ∧
    ((∃k,Binary.Report (sender n a b) [2,1,0] 2 k 0) ↔ marked a b) := by
  have u := detect n (by unfold tick;split <;> omega) (firesAt n a b)
    (fun e => forever n a b (Classical.byContradiction e))
  rw [source]
  exact ⟨u.1,u.2.1,u.2.2.1,u.2.2.2,fun ⟨k,h⟩ => ((report n a b k).mp h).1,
    fun h => ⟨_,(report n a b _).mpr ⟨h,rfl⟩⟩⟩

theorem longTest (u : Nat) (l : u<512) :
    ((∃i,low3 (longRun n u) i) ↔ u=91) ∧ ((∃i,low2 (longRun n u) i) ↔ u=91) :=
  let h := detect n (t:=tick n true) (p:=u=91) (by unfold tick;split <;> omega)
    (fun e => by rw [e,longReal];exact firesAt n _ _ (by decide)) (longVeto n u l)
  ⟨h.1,h.2.1⟩

theorem shortTest (u : Nat) (l : u<4) :
    ((∃i,low3 (shortRun n u) i) ↔ u=3) ∧ ((∃i,low2 (shortRun n u) i) ↔ u=3) :=
  let h := detect n (t:=tick n false) (p:=u=3) (by unfold tick;split <;> omega)
    (fun e => by rw [e,shortReal];exact firesAt n _ _ (by decide)) (shortVeto n u l)
  ⟨h.1,h.2.1⟩

theorem raceTest (u v : Bool) :
    ((∃i,low3 (dual n a b u v) i) ↔ gate a b u v=true) ∧
    ((∃i,low2 (dual n a b u v) i) ↔ gate a b u v=true) :=
  let h := detect n (by split <;> first | omega | (split <;> omega)) (diagnostic n a b u v).1
    (fun e => (diagnostic n a b u v).2 (Bool.eq_false_iff.mpr e))
  ⟨h.1,h.2.1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Counterpoint
