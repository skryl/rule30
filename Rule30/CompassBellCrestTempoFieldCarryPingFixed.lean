import Rule30.CompassBellCrestTempoFieldCarryPingOnset

/-! From marked contacts and source steps to one stationary cell, with fixed exteriors. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Ping
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Lilt (pulse)

variable {m : Menu} {x : Row} {r : Nat → Row} {a : Bool} {t i j k n : Nat}

open Choral (programRow)
open Peal (deck entry reaches Start)

variable {w : Word} {d : Nat}

theorem live (w : Word) (t : Nat) :
    report (run (programRow w)) t ↔ Echo.report (run (programRow w)) t := by
  obtain ⟨h,p⟩ := Choral.loaded (deck w)
  exact (receive h p (Echo.coded w) t).trans (Echo.exact (Echo.live w) (Echo.coded w) t).symm

theorem contact (w : Word) (t : Nat) :
    report (run (programRow w)) t ↔
      ∃k,t=Choral.second (programRow w) k+613 ∧ Choral.raw (programRow w) k=true := by
  rw [live,Echo.contact]

theorem agree (w : Word) (d t n : Nat) (l : t≤reaches w d) :
    test (Echo.orbit w d) n t ↔ test (run (programRow w)) n t := by
  have s (i : Nat) (u : i≤t) : atSite (Echo.orbit w d) i=atSite (run (programRow w)) i :=
    Choral.oak w d _ (by omega)
  rw [test,test,s t (by omega),s (t-793) (by omega),s (t-793-period*n) (by omega),
    s (t-period*(n+1)) (by omega)]

theorem retained (w : Word) (d t : Nat) (l : t≤reaches w d) :
    report (Echo.orbit w d) t ↔ Echo.report (Echo.orbit w d) t := by
  rw [(Echo.retained _ _).report l,←live,report,report,agree w d _ 1 l,agree w d _ 2 l]

theorem source (w : Word) (d t : Nat) (l : t≤reaches w d) :
    report (Echo.orbit w d) t ↔ ∃k,t=pulse k ∧ Peal.marked w (Chime.date (deck w) k+1) :=
  (retained w d t l).trans (Echo.reports w d l)

theorem raw (w : Word) (d k : Nat) (l : k≤(deck w).length+d) :
    report (Echo.orbit w d) (pulse k) ↔ Choral.raw (Choral.fixed w d) k=true :=
  (retained w d _ (Echo.range l)).trans (Echo.atPulse w d k l)

theorem silent (h : ¬∃n,Start w n) (d t : Nat) : ¬report (Echo.orbit w d) t := by
  rw [Echo.orbit,Choral.calm h,←Choral.constant h,live,Choral.constant h,←Choral.calm h d]
  exact Echo.silent h d t

theorem first (h : Start w n) (d : Nat) :
    test (Echo.orbit w d) 1 (Lilt.clock n) ∧ ∀i<Lilt.clock n,¬report (Echo.orbit w d) i := by
  have z := h.margin d
  have q := Lilt.timing n
  have l : Lilt.clock n≤reaches w d := by omega
  have f := Echo.firstReport h d
  have early (i : Nat) (a : i<Lilt.clock n) : ¬report (Echo.orbit w d) i := by
    rw [retained _ _ _ (by omega)]
    exact f.2 i a
  refine ⟨?_,early⟩
  obtain ⟨u,p⟩ := Choral.loaded (deck w)
  have s := Echo.coded w
  have v := ((Echo.retained w d).report l).mp f.1
  obtain ⟨k,e,g⟩ := (Echo.exact (Echo.live w) s _).mp v
  obtain ⟨i,a,b⟩ := Echo.hasOnset (s.2 0).1 (Echo.live w) g
  have j : test (Echo.orbit w d) 1 i := by
    rw [agree w d i 1 (by omega)]
    exact (start u p i).mpr b
  have eq : Lilt.clock n=i := by
    apply Classical.byContradiction
    intro ne
    exact early i (by omega) (Or.inl j)
  rwa [eq]

theorem complete (w : Word) (d : Nat) :
    (∃t,test (Echo.orbit w d) 1 t) ↔ Halts CTS.next Chime.target.marked (entry w) := by
  rw [Peal.halts]
  constructor
  · rintro ⟨t,g⟩
    exact Classical.byContradiction (fun h => silent h d t (Or.inl g))
  rintro ⟨n,h⟩
  exact ⟨_,(first h d).1⟩

theorem encoded (d : Nat) :
    ∃E : Encoding,∀w,
      let x := E.row (Recur.Tag.input (deck w))
      x=Choral.fixed w d ∧
      ((∃t,test (run x) 1 t) ↔ Halts CTS.next Chime.target.marked (entry w)) ∧
      (∀t≤reaches w d,report (run x) t ↔
        ∃k,t=pulse k ∧ Peal.marked w (Chime.date (deck w) k+1)) := by
  obtain ⟨E,q⟩ := Choral.encoded d
  refine ⟨E,fun w => ?_⟩
  dsimp only
  rw [(q w).1]
  exact ⟨rfl,complete _ _,source _ _⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Ping
