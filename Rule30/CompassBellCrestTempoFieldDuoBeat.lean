import Rule30.CompassBellCrestTempoFieldDuoCode
import Rule30.CompassBellCrestTempoFieldBeat

/-! Full site-2 histories, with no resets of the phase at the
two pulse dates or at the raw second launch. All edits are at
one cell of one row each. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Duo
open Rule30.HiddenTile.Difference.Pivot.Five.Stock (flip)

def primary (x : Row) (e : Bool) := mark (run x 111) (firstCell-1) e
def secondary (x : Row) (e f : Bool) := mark (run (firstWrite x e) 39) (secondCell-1) f
def sample (x : Row) (e f : Bool) (t : Nat) :=
  if t<111 then run x t 2
  else if t<151 then run (primary x e) (t-111) 2
  else run (secondary x e f) (t-151) 2

def rawSample (x : Row) (a : Bool) (t : Nat) :=
  if t<delay a then run x t 2 else run (revised x a) (t-delay a) 2

variable {x : Row} {a b : Bool}

theorem System.firstStep (s : System x a b) (e : Bool) :
    run (primary x e) 1=firstWrite x e := by
  cases e
  · simp only [primary,firstWrite,mark,Bool.false_eq_true,↓reduceIte,←run_add]
  exact s.first.2.2

theorem System.secondStep (s : System x a b) (e f : Bool) :
    run (secondary x e f) 1=secondWrite x e f := by
  cases f
  · simp only [secondary,secondWrite,mark,Bool.false_eq_true,↓reduceIte,←run_add]
  exact (s.second e).2.2

theorem remote (y : Row) (j : Int) (e : Bool) (t : Nat)
    (l : 2+↑t<j) : run (mark y j e) t 2=run y t 2 := by
  cases e
  · rfl
  apply light_cone
  intro i _ hi
  rw [mark,if_pos rfl,Rule30.HiddenTile.Difference.Pivot.Five.Stock.flip,if_neg (by omega)]

theorem start (x : Row) (e f : Bool) (i : Nat) (u : i<160) :
    sample x e f i=run x i 2 := by
  have z := indices
  rw [sample]
  split
  · rfl
  split
  · rw [primary,remote _ _ _ _ (by omega),←run_add, Nat.add_sub_of_le (by omega)]
  rw [secondary,remote _ _ _ _ (by omega),←run_add,firstWrite,remote _ _ _ _ (by omega),
    ←run_add,show 112+(39+(i-151))=i by omega]

theorem System.after (s : System x a b) (e f : Bool) (i : Nat) :
    sample x e f (160+i)=run (run (secondWrite x e f) 8) i 2 := by
  rw [sample,if_neg (by omega),if_neg (by omega),show 160+i-151=1+8+i by omega,
    run_add,run_add,s.secondStep]

theorem System.clock (s : System x a b) (e f : Bool) :
    FieldBeat.clock (sample x e f) 33754 (Duo.answer a b e f) := by
  obtain ⟨g,l⟩ := s.exit e f
  have h := FieldBeat.full (t:=160) s.opens.1 g (start x e f) (s.after e f)
  rw [←show lastBit=Key.tap (Focus.station 160) from rfl,l,show ∀u : Bool,(u == true)=u by intro u;cases u <;> rfl] at h
  exact h

theorem System.ordinary (s : System x a b) :
    FieldBeat.clock (FieldBeat.column x) 33754 (a||b) := by
  obtain ⟨g,l⟩ := s.opens
  have h := FieldBeat.ordinary (t:=160) g
  rw [←show lastBit=Key.tap (Focus.station 160) from rfl,l,show ∀u : Bool,(u == true)=u by intro u;cases u <;> rfl] at h
  exact h

theorem System.heartbeat (s : System x a b) (i : Nat) :
    Column.Heartbeat.breaks x i ↔ (a||b)=true ∧ i=33754 := s.ordinary.time i

theorem System.intervention (s : System x a b) (i : Nat) :
    (FieldBeat.breaks (sample x true false) i ↔ (!a||b)=true ∧ i=33754) ∧
    (FieldBeat.breaks (sample x false true) i ↔ (a||!b)=true ∧ i=33754) ∧
    (FieldBeat.breaks (sample x true true) i ↔ (!b)=true ∧ i=33754) :=
  ⟨(s.clock true false).time i,(s.clock false true).time i,(s.clock true true).time i⟩

theorem System.revisedEnd (s : System x a b) :
    let z := run (revised x a) (160-delay a)
    Key.Open z station true ∧ z lastBit=(a||!b) := by
  obtain ⟨_,_,_,_,g⟩ := chain s.revise false false
  have l : delay a≤6 := by cases a <;> decide
  simp only [mark,Bool.false_eq_true,↓reduceIte,←run_add] at g
  rw [show 8-delay a+104+40+8=160-delay a by omega] at g
  obtain ⟨_,_,u,w⟩ := secondTap a b
  obtain ⟨h,r⟩ := g.finish u
  exact ⟨h,r.trans w⟩

theorem System.revisedClock (s : System x a b) :
    FieldBeat.clock (rawSample x a) 33754 (a||!b) := by
  obtain ⟨g,l⟩ := s.revisedEnd
  have r := indices
  have u : delay a≤6 := by cases a <;> decide
  have h := FieldBeat.full (y:=rawSample x a) (t:=160) s.opens.1 g (by
    intro i hi
    rw [rawSample]
    split
    · rfl
    have v := remote (run x (delay a)) (low+↑(delay a)) true (i-delay a) (by omega)
    rw [←run_add,Nat.add_sub_of_le (by omega)] at v
    exact v) (by
    intro i
    rw [rawSample,if_neg (by omega),←run_add,show 160+i-delay a=160-delay a+i by omega])
  rw [←show lastBit=Key.tap (Focus.station 160) from rfl,l,show ∀u : Bool,(u == true)=u by intro u;cases u <;> rfl] at h
  exact h

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Duo
