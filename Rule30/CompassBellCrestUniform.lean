import Rule30.CompassBellCrestUniformPass

/-!
Fixed physical detectors and a finite observer for any program
whose unmarked appendants share both residues. All actual
lengths and populations may differ. Graph preparation is finite
and independent of the input word.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Uniform
open Plan (Target)
open Pulse (Word)
open Aligned (Before frame originPhase residue colours)
open Ribbon (trigger)

def raw (p : Target) (w : Word) :=
  label p (residue p w.length) (residue p (w.count true)) (originPhase p)
    (colours p (originPhase p) w)

theorem entered (p : Target) (w : Word) : records p (p.start w)=raw p w := by
  simp only [records,Aligned.roots,Aligned.sourcePhase,Target.start,Plan.erase_pack,population,
    raw,residue,originPhase]

def evaluate (p : Target) (w : Word) (d : Nat) := frame p (p.start w) d

theorem correct (p : Target) : Deck.Correct (evaluate p) := fun _ _ _ => rfl

namespace Pattern

variable {p : Target} (a : Pattern p)

def data (w : Word) (d : Nat) := (raw p w).map (a.route d)

theorem count (w : Word) (d : Nat) : (a.data w d).length=w.count true := by
  rw [data,raw,List.length_map,labelLen,population]

theorem fits (w : Word) (d : Nat) : (a.data w d).length≤Padded.span p w d := by
  rw [count]
  exact Nat.le_trans List.count_le_length
    (Nat.le_trans (Nat.le_max_right _ _) (Padded.room p w d))

theorem current (w : Word) (d : Nat) (h : Before p (p.start w) d) :
    true∈a.data w d ↔ p.reports (frame p (p.start w) d) := by
  rw [data,←entered,List.mem_map]
  change a.present (p.start w) d ↔ _
  rw [a.comparison]
  constructor
  · rintro ⟨i,l,g⟩
    by_cases e : i=d
    · rwa [←e]
    exact False.elim (h i (by omega) g)
  exact fun g => ⟨d,Nat.le_refl _,g⟩

def deck : Deck p :=
  ⟨a.stop+1,a.data,a.fits,a.current,fun w => a.early (p.start w)⟩

def construction (upper : Bool) : p.Construction (id : Word → Word) :=
  a.deck.construction (correct p) upper

theorem exact (w : Word) :
    (trigger.eventually (a.deck.code.row w) ↔
      Halts CTS.next p.marked (CTS.initial p.prog w)) ∧
    (Relay.alarm.eventually (a.deck.code.row w) ↔
      Halts CTS.next p.marked (CTS.initial p.prog w)) := a.deck.exact (correct p) w

theorem certificate (upper : Bool) :
    ∃ c : p.Construction (id : Word → Word),
      c.det=Padded.detector upper ∧ c.enc=a.deck.code ∧
      ∀ w, c.det.eventually (c.enc.row w) ↔
          Halts CTS.next p.marked (CTS.initial p.prog w) :=
  ⟨a.construction upper,rfl,rfl,fun w => ((a.construction upper).correct w).symm⟩

end Pattern
end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Uniform
