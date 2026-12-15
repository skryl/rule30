import Rule30.CompassBellCrestTempoFieldCarryEchoFixed

/-! One coding for every input length and any fixed extra margin.
The clock reads all source data and all marked head dates through that margin. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Echo
open Pulse (Word)
open Recur
open Choral


open Peal (deck atTurn radius reaches Start entry)
open Lilt (pulse)

variable {w : Word} {d i n k t : Nat}

def first (r : Nat → Row) (t : Nat) := report r t ∧ ∀i<t,¬report r i

theorem atPulse (w : Word) (d k : Nat) (g : k≤(deck w).length+d) :
    report (orbit w d) (pulse k) ↔ Choral.raw (Choral.fixed w d) k=true := by
  rw [reports _ _ (range g),Choral.markAt g]
  constructor
  · rintro ⟨i,p,q⟩
    rwa [show k=i by unfold pulse period at p;omega]
  exact fun h => ⟨k,rfl,h⟩

theorem firstReport (h : Start w n) (d : Nat) : first (orbit w d) (Lilt.clock n) := by
  have g := h.margin d
  have p := Lilt.timing n
  have f := Choral.firstReport h
  constructor
  · rw [(retained w d).report (by omega : Lilt.clock n≤reaches w d),later,p.2.1]
    exact f.1
  intro i a
  rw [(retained w d).report (by omega : i≤reaches w d),later]
  exact f.2 _ (by omega)

theorem silent (h : ¬∃n,Start w n) (d t : Nat) : ¬report (orbit w d) t := by
  rw [orbit,Choral.calm h,←Choral.constant h,later,Choral.constant h]
  exact Choral.silent _

theorem complete (w : Word) (d : Nat) :
    (∃t,report (orbit w d) t) ↔ Halts CTS.next Chime.target.marked (entry w) := by
  rw [Peal.halts]
  constructor
  · rintro ⟨t,g⟩
    exact Classical.byContradiction (fun h => silent h d t g)
  rintro ⟨n,h⟩
  exact ⟨_,(firstReport h d).1⟩

theorem read (w : Word) (d n i : Nat) (l : n<w.length) (p : i<3) :
    Lilt.missed (orbit w (d+1)) (Lilt.clock n+period*i) ↔ w[n]?=some true := by
  have g : Lilt.clock n+period*i≤reaches w (d+1) := by
    unfold Lilt.clock pulse reaches radius period atTurn
    rw [Peal.size]
    omega
  exact ((retained _ _).edge g 3).trans (data w n i p)

theorem encoded (d : Nat) :
    ∃E : Encoding,∀w,
      let x := E.row (Recur.Tag.input (deck w))
      x=Choral.fixed w (d+1) ∧
      ((∃t,report (run x) t) ↔ Halts CTS.next Chime.target.marked (entry w)) ∧
      (∀t≤reaches w (d+1),report (run x) t ↔
        ∃k,t=pulse k ∧ Peal.marked w (Chime.date (deck w) k+1)) ∧
      (∀n<w.length,∀i<3,Lilt.missed (run x) (Lilt.clock n+period*i) ↔ w[n]?=some true) := by
  obtain ⟨E,q⟩ := Choral.encoded (d+1)
  refine ⟨E,fun w => ?_⟩
  dsimp only
  rw [(q w).1]
  exact ⟨rfl,complete _ _,fun _ p => reports _ _ p,fun _ a _ g => read _ _ _ _ a g⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Echo
