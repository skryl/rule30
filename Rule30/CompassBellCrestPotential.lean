import Rule30.CompassBellCrestPotentialFrame

/-!
Compile a phase potential into the standard physical deck.
Only the invariant residue and initial pair labels depend
on the input. All predecessor sets depend on the program.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Potential.Law
open Plan (Target)
open Pulse (Word)
open Aligned (Before frame)
open Ribbon (trigger)

variable {p : Target} (a : Law p)

def data (w : Word) (d : Nat) := (a.start w).map ((a.graph (a.bias w)).route d)

theorem count (w : Word) (d : Nat) : (a.data w d).length=w.count true := by
  rw [data,start,tags,List.length_map,paintLength,Uniform.population]

theorem fits (w : Word) (d : Nat) : (a.data w d).length≤Padded.span p w d := by
  rw [count]
  exact Nat.le_trans List.count_le_length
    (Nat.le_trans (Nat.le_max_right _ _) (Padded.room p w d))

theorem current (w : Word) (d : Nat) (h : Before p (p.start w) d) :
    true∈a.data w d ↔ p.reports (frame p (p.start w) d) := by
  rw [data,←(a.initial w).2,List.mem_map]
  change a.present (a.bias w) (p.start w) d ↔ _
  rw [a.comparison _ _ _ (a.initial w).1]
  constructor
  · rintro ⟨i,l,g⟩
    by_cases e : i=d
    · rwa [←e]
    exact False.elim (h i (by omega) g)
  exact fun g => ⟨d,Nat.le_refl _,g⟩

def deck : Deck p := ⟨a.height,a.data,a.fits,a.current,a.early⟩

def construction (upper : Bool) : p.Construction (id : Word → Word) :=
  a.deck.construction a.correct upper

theorem exact (w : Word) :
    (trigger.eventually (a.deck.code.row w) ↔
      Halts CTS.next p.marked (CTS.initial p.prog w)) ∧
    (Relay.alarm.eventually (a.deck.code.row w) ↔
      Halts CTS.next p.marked (CTS.initial p.prog w)) := a.deck.exact a.correct w

theorem certificate (upper : Bool) :
    ∃ c : p.Construction (id : Word → Word),
      c.det=Padded.detector upper ∧ c.enc=a.deck.code ∧
      c.read=a.deck.read a.recover ∧
      ∀ w, c.det.eventually (c.enc.row w) ↔
          Halts CTS.next p.marked (CTS.initial p.prog w) :=
  ⟨a.construction upper,rfl,rfl,rfl,fun w => ((a.construction upper).correct w).symm⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Potential.Law
